-- Prove2me | solution 1 for HypRecov.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:31:31.931219+00:00
-- url     : https://prove2.me/submissions/e8e9bda2-f1dc-42f6-b844-16cc29f611a4

import Mathlib
import Definitions.hex_d5.hex_71.Def_HypRecov_inclusionMatrix

open HypRecov

namespace HypRecov.FB

open Finset

theorem choose_cast_ne_zero (𝕜 : Type) [Field 𝕜] {b q r : ℕ} (hqr : q ≤ r)
    (hchar : (r.factorial : 𝕜) ≠ 0) : (((r - b).choose (q - b) : ℕ) : 𝕜) ≠ 0 := by
  have h1 : (r - b).choose (q - b) ∣ r.factorial := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.sub_le r b))
    rw [← Nat.choose_mul_factorial_mul_factorial (show q - b ≤ r - b by omega), mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := h1
  intro h0
  apply hchar
  rw [hk, Nat.cast_mul, h0, zero_mul]

/-- Fragment-update identity (clause 3), for an arbitrary `r`-set `e`. -/
theorem update_identity (𝕜 : Type) [Field 𝕜] {n q r : ℕ} (hqr : q ≤ r)
    (hchar : (r.factorial : 𝕜) ≠ 0) (c : Finset (Fin n) → 𝕜) (e : Finset (Fin n))
    (he : e.card = r) :
    ∑ A ∈ e.powersetCard q,
        ∑ B ∈ A.powerset, c B / (((r - B.card).choose (q - B.card) : ℕ) : 𝕜) =
      ∑ B ∈ e.powerset.filter (fun B => B.card ≤ q), c B := by
  rw [Finset.sum_comm' (t' := e.powerset.filter (fun B => B.card ≤ q))
    (s' := fun B => (e.powersetCard q).filter (B ⊆ ·))]
  · refine Finset.sum_congr rfl fun B hB => ?_
    simp only [mem_filter, mem_powerset] at hB
    rw [Finset.sum_const, card_filter_powersetCard_subset B e q hB.1 hB.2, he, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (choose_cast_ne_zero 𝕜 hqr hchar)
  · intro A B
    simp only [mem_powersetCard, mem_powerset, mem_filter]
    constructor
    · rintro ⟨⟨hAe, hAq⟩, hBA⟩
      exact ⟨⟨⟨hAe, hAq⟩, hBA⟩, hBA.trans hAe, hAq ▸ card_le_card hBA⟩
    · rintro ⟨⟨⟨hAe, hAq⟩, hBA⟩, _, _⟩
      exact ⟨⟨hAe, hAq⟩, hBA⟩

/-- The span of rows as explicit combinations. -/
theorem mem_span_iff (𝕜 : Type) [Field 𝕜] (n q r : ℕ)
    (P : {e : Finset (Fin n) // e.card = r} → 𝕜) :
    P ∈ Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r)) ↔
      ∃ g : {A : Finset (Fin n) // A.card = q} → 𝕜,
        ∀ e, P e = ∑ A, g A * inclusionMatrix 𝕜 n q r A e := by
  show P ∈ Submodule.span 𝕜 (Set.range fun A => inclusionMatrix 𝕜 n q r A) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun e => ?_⟩
    rw [← hg]
    simp [Finset.sum_apply]
  · rintro ⟨g, hg⟩
    refine ⟨g, funext fun e => ?_⟩
    rw [hg e]
    simp [Finset.sum_apply]

theorem clause1 (𝕜 : Type) [Field 𝕜] (n q r : ℕ)
    (P : {e : Finset (Fin n) // e.card = r} → 𝕜) :
    (∃ L : ({A : Finset (Fin n) // A.card = q} → 𝕜) →ₗ[𝕜] 𝕜,
          ∀ x : {e : Finset (Fin n) // e.card = r} → Bool,
            L ((inclusionMatrix 𝕜 n q r).mulVec (fun e => if x e then 1 else 0)) =
              ∑ e, (if x e then (1 : 𝕜) else 0) * P e) ↔
        P ∈ Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r)) := by
  rw [mem_span_iff]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun A => L (Pi.single A 1), fun e0 => ?_⟩
    have h := hL (fun e => decide (e = e0))
    have hv : (fun e => if decide (e = e0) then (1 : 𝕜) else 0) = Pi.single e0 1 := by
      funext e; by_cases h : e = e0 <;> simp [h]
    rw [hv] at h
    simp only [decide_eq_true_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    rw [← h, LinearMap.pi_apply_eq_sum_univ L]
    refine Finset.sum_congr rfl fun A _ => ?_
    have : (fun j => if A = j then (1 : 𝕜) else 0) = Pi.single A 1 := by
      funext j; by_cases h : A = j <;> simp [h, eq_comm]
    rw [this, smul_eq_mul, mul_comm]
    congr 1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · rintro ⟨g, hg⟩
    let L : ({A : Finset (Fin n) // A.card = q} → 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun y => ∑ A, g A * y A
        map_add' := fun y z => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ => by ring }
    refine ⟨L, fun x => ?_⟩
    show ∑ A, g A * (inclusionMatrix 𝕜 n q r).mulVec _ A = _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hg e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    ring

theorem clause2 (𝕜 : Type) [Field 𝕜] (n q r : ℕ) (hqr : q ≤ r)
    (hchar : (r.factorial : 𝕜) ≠ 0) :
    ((Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r)) :
        Set ({e : Finset (Fin n) // e.card = r} → 𝕜)) =
      {P | ∃ c : Finset (Fin n) → 𝕜, ∀ e,
        P e = ∑ B ∈ e.1.powerset.filter (fun B => B.card ≤ q), c B}) := by
  ext P
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hP
    let S : Submodule 𝕜 ({e : Finset (Fin n) // e.card = r} → 𝕜) :=
      { carrier := {P | ∃ c : Finset (Fin n) → 𝕜, ∀ e,
          P e = ∑ B ∈ e.1.powerset.filter (fun B => B.card ≤ q), c B}
        add_mem' := by
          rintro P1 P2 ⟨c1, h1⟩ ⟨c2, h2⟩
          exact ⟨c1 + c2, fun e => by simp [h1 e, h2 e, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, fun e => by simp⟩
        smul_mem' := by
          rintro a P1 ⟨c1, h1⟩
          exact ⟨a • c1, fun e => by simp [h1 e, Finset.mul_sum]⟩ }
    have hle : Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r)) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨A, rfl⟩
      refine ⟨fun B => if B = A.1 then 1 else 0, fun e => ?_⟩
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_powerset, A.2, le_refl, and_true]
      rfl
    exact hle hP
  · rintro ⟨c, hc⟩
    rw [mem_span_iff]
    refine ⟨fun A => ∑ B ∈ A.1.powerset, c B / (((r - B.card).choose (q - B.card) : ℕ) : 𝕜),
      fun e => ?_⟩
    rw [hc e, ← update_identity 𝕜 hqr hchar c e.1 e.2]
    simp only [inclusionMatrix, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_subtype ((univ : Finset (Fin n)).powersetCard q)
      (p := fun A : Finset (Fin n) => A.card = q) (by simp [mem_powersetCard])
      (fun A => if A ⊆ e.1 then
        ∑ B ∈ A.powerset, c B / (((r - B.card).choose (q - B.card) : ℕ) : 𝕜) else 0),
      ← Finset.sum_filter]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto

end HypRecov.FB

theorem solution (𝕜 : Type) [Field 𝕜] (n q r : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r)
    (hrn : r ≤ n) (hchar : (r.factorial : 𝕜) ≠ 0) :
    (∀ P : {e : Finset (Fin n) // e.card = r} → 𝕜,
      (∃ L : ({A : Finset (Fin n) // A.card = q} → 𝕜) →ₗ[𝕜] 𝕜,
          ∀ x : {e : Finset (Fin n) // e.card = r} → Bool,
            L ((inclusionMatrix 𝕜 n q r).mulVec (fun e => if x e then 1 else 0)) =
              ∑ e, (if x e then (1 : 𝕜) else 0) * P e) ↔
        P ∈ Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r))) ∧
    ((Submodule.span 𝕜 (Set.range (inclusionMatrix 𝕜 n q r)) :
        Set ({e : Finset (Fin n) // e.card = r} → 𝕜)) =
      {P | ∃ c : Finset (Fin n) → 𝕜, ∀ e,
        P e = ∑ B ∈ e.1.powerset.filter (fun B => B.card ≤ q), c B}) ∧
    ∀ (c : Finset (Fin n) → 𝕜) (e : {e : Finset (Fin n) // e.card = r}),
      ∑ A ∈ e.1.powersetCard q,
          ∑ B ∈ A.powerset, c B / (((r - B.card).choose (q - B.card) : ℕ) : 𝕜) =
        ∑ B ∈ e.1.powerset.filter (fun B => B.card ≤ q), c B :=
  ⟨fun P => HypRecov.FB.clause1 𝕜 n q r P, HypRecov.FB.clause2 𝕜 n q r hqr hchar,
    fun c e => HypRecov.FB.update_identity 𝕜 hqr hchar c e.1 e.2⟩
