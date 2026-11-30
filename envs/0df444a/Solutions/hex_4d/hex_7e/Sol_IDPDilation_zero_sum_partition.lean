-- Prove2me | solution 1 for IDPDilation.zero_sum_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:35.857783+00:00
-- url     : https://prove2.me/submissions/219255fb-3445-4112-babe-4a0517d30af9

import Mathlib
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
section
open Matrix
namespace FourBlockIP.FPT.L5
def Conf {τ : Type*} (y x : τ → ℤ) : Prop := ∀ j, 0 ≤ y j * x j ∧ |y j| ≤ |x j|
def GraverDecomp {ρ τ : Type*} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) : Prop :=
  ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
    (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = x
def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x
def lcmUpTo (K : ℕ) : ℕ := (Finset.Icc 1 K).lcm id
def kbar (r U : ℕ) : ℕ := (2 * (4 * r + 1) * U + 1) ^ r
def Mprime (K : ℕ) : ℕ := K * lcmUpTo K
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace FourBlockIP.FPT.L5.K3
theorem conf_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type*} (y x : τ → ℤ) :
    Conf y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  simp only [Conf, conf_iff]
theorem conf_trans {τ : Type*} {g y x : τ → ℤ} (h1 : Conf g y) (h2 : Conf y x) : Conf g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type*} {y x : τ → ℤ} (h : Conf y x) : Conf (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type*} (x : τ → ℤ) : Conf x x := by
  rw [conf_iff']; intro j; omega
section
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conf y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end
end FourBlockIP.FPT.L5.K3
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) :
    GraverDecomp A ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ) := by
  classical
  intro x
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conf y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hpos : ∀ z : τ → ℤ, z ≠ 0 → 0 < ∑ j, (z j).natAbs := by
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := hpos _ hxy0; omega) y rfl hy
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := hpos _ hy0; omega) (x - y) rfl
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero])
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3⟩
      · obtain ⟨a1, a2, a3⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    have hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x := hsplit
    have hb := minimal_bound A Δ hA x hx hmin
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    refine ⟨hx, conf_refl _, fun j => ?_⟩
    have h1 : (g j).natAbs ≤ ∑ j, (g j).natAbs :=
      Finset.single_le_sum (f := fun j => (g j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ((g j).natAbs : ℤ) ≤ ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ : ℕ) := by
      exact_mod_cast h1.trans hb
    rw [Int.abs_eq_natAbs]; exact h2
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp_col {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (B : Matrix ρ (Fin 1) ℤ) (Δ : ℕ) (hB : ∀ i j, |B i j| ≤ (Δ : ℤ)) :
    GraverDecomp (Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ)) (max Δ 1) := by
  intro x hx
  set t := x (Sum.inl 0)
  have hw : ∀ i, x (Sum.inr i) = - (t * B i 0) := by
    intro i
    have := congrFun hx (Sum.inl i)
    rw [Matrix.fromBlocks_mulVec] at this
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply,
      Pi.zero_apply] at this
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply] at this
    have ht : t = x (Sum.inl 0) := rfl
    rw [← ht] at this; linarith
  set g : Fin 1 ⊕ ρ → ℤ := Sum.elim (fun _ => Int.sign t) (fun i => - (Int.sign t * B i 0))
  have hgx : x = (t.natAbs : ℤ) • g := by
    funext j
    rcases j with j | i
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp only [g, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      have := Int.sign_mul_natAbs t; rw [mul_comm] at this; exact this.symm
    · simp only [g, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      rw [hw i]
      have := Int.sign_mul_natAbs t
      calc -(t * B i 0) = -((Int.sign t * (t.natAbs : ℤ)) * B i 0) := by rw [this]
        _ = (t.natAbs : ℤ) * -(Int.sign t * B i 0) := by ring
  have hgk : Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ) *ᵥ g = 0 := by
    funext j
    rcases j with i | i
    · rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply, g,
        Sum.elim_inr, Pi.zero_apply]
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply, Sum.elim_inl]
      ring
    · exact Fin.elim0 i
  refine ⟨List.replicate t.natAbs g, ?_, ?_⟩
  · intro g' hg'
    rw [List.eq_of_mem_replicate hg']
    refine ⟨hgk, ?_, ?_⟩
    · rw [conf_iff']
      intro j
      rcases j with j | i
      · have : j = 0 := Subsingleton.elim _ _
        subst this
        simp only [g, Sum.elim_inl]
        show (0 ≤ t.sign ∧ t.sign ≤ t) ∨ (t ≤ t.sign ∧ t.sign ≤ 0)
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h; omega
        · have := Int.sign_eq_zero_iff_zero.mp h; omega
        · have := Int.sign_eq_neg_one_iff_neg.mp h; omega
      · simp only [g, Sum.elim_inr]
        rw [hw i]
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · right; constructor <;> nlinarith
          · left; constructor <;> nlinarith
        · have := Int.sign_eq_zero_iff_zero.mp h; rw [this]; simp
        · have := Int.sign_eq_neg_one_iff_neg.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · left; constructor <;> nlinarith
          · right; constructor <;> nlinarith
    · intro j
      have hs : |Int.sign t| ≤ 1 := by
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h] <;> simp
      rcases j with j | i
      · simp only [g, Sum.elim_inl]
        calc |Int.sign t| ≤ 1 := hs
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right Δ 1
      · simp only [g, Sum.elim_inr, abs_neg, abs_mul]
        calc |Int.sign t| * |B i 0| ≤ 1 * Δ := mul_le_mul hs (hB i 0) (abs_nonneg _) (by norm_num)
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by rw [one_mul]; exact_mod_cast le_max_left Δ 1
  · rw [List.sum_replicate, hgx, natCast_zsmul]
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace IDPDilation.ZSAux
open FourBlockIP.FPT.L5 FourBlockIP.FPT.L5.K3
theorem graver_decomp_l1 {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ), (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧
      ∑ j, (g j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ) ∧ gs.sum = x := by
  classical
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conf y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hpos : ∀ z : τ → ℤ, z ≠ 0 → 0 < ∑ j, (z j).natAbs := by
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := hpos _ hxy0; omega) y hy rfl
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := hpos _ hy0; omega) (x - y)
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero]) rfl
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3⟩
      · obtain ⟨a1, a2, a3⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    have hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x := hsplit
    have hb := minimal_bound A Δ hA x hx hmin
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hx, conf_refl _, hb⟩
theorem list_sum_apply {τ : Type} : ∀ (L : List (τ → ℤ)) (i : τ),
    L.sum i = ∑ l : Fin L.length, L.get l i
  | [], i => by simp
  | a :: L, i => by
    rw [List.sum_cons, Pi.add_apply, list_sum_apply L i]
    exact (Fin.sum_univ_succ (f := fun l : Fin (L.length + 1) => (a :: L).get l i)).symm
theorem zero_sum_partition {d k : ℕ} (B : ℕ) (z : Fin k → Fin d → ℤ) (hz : ∀ i j, |z i j| ≤ (B : ℤ))
    (hsum : ∑ i, z i = 0) :
    ∃ (c : ℕ) (part : Fin k → Fin c), (∀ l, ∑ i ∈ Finset.univ.filter (fun i => part i = l), z i = 0) ∧
      ∀ l, (Finset.univ.filter (fun i => part i = l)).card ≤ (2 * d * B + 1) ^ d := by
  classical
  set Z : Matrix (Fin d) (Fin k) ℤ := Matrix.of fun j i => z i j with hZ
  have hZb : ∀ j i, |Z j i| ≤ (B : ℤ) := fun j i => hz i j
  have h1 : Z *ᵥ (fun _ => (1 : ℤ)) = 0 := by
    funext j
    have := congrFun hsum j
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    simp [Matrix.mulVec, dotProduct, hZ, this]
  obtain ⟨gs, hgs, hgsum⟩ := graver_decomp_l1 Z B hZb _ h1
  simp only [Fintype.card_fin] at hgs
  set G : Fin gs.length → Fin k → ℤ := fun l => gs.get l with hG
  have hGs : ∀ l, Z *ᵥ G l = 0 ∧ Conf (G l) (fun _ => (1 : ℤ)) ∧
      ∑ j, (G l j).natAbs ≤ (2 * d * B + 1) ^ d := fun l => hgs _ (List.get_mem gs l)
  have h01 : ∀ l i, G l i = 0 ∨ G l i = 1 := by
    intro l i
    obtain ⟨_, hc, _⟩ := hGs l
    have := hc i
    simp only [mul_one, abs_one] at this
    rcases this with ⟨h1, h2⟩
    rw [abs_le] at h2; omega
  have hcol : ∀ i, ∑ l, G l i = 1 := by
    intro i
    have := congrFun hgsum i
    rw [← this, list_sum_apply]
  have hex : ∀ i, ∃ l, G l i = 1 := by
    intro i
    by_contra h
    push Not at h
    have : ∑ l, G l i = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rcases h01 l i with h' | h'
      · exact h'
      · exact absurd h' (h l)
    rw [hcol i] at this; exact one_ne_zero this
  have huniq : ∀ i l l', G l i = 1 → G l' i = 1 → l = l' := by
    intro i l l' hl hl'
    by_contra hne
    have hle : G l i + G l' i ≤ ∑ m, G m i := by
      have hp : ∑ m ∈ ({l, l'} : Finset _), G m i = G l i + G l' i := Finset.sum_pair hne
      rw [← hp]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro m _ _
      rcases h01 m i with h' | h' <;> omega
    rw [hcol i, hl, hl'] at hle; omega
  choose part hpart using hex
  have hind : ∀ l i, G l i = if part i = l then 1 else 0 := by
    intro l i
    split_ifs with h
    · rw [← h]; exact hpart i
    · rcases h01 l i with h' | h'
      · exact h'
      · exact absurd (huniq i _ _ (hpart i) h') h
  refine ⟨gs.length, part, ?_, ?_⟩
  · intro l
    obtain ⟨hk, _, _⟩ := hGs l
    funext j
    have := congrFun hk j
    simp only [Matrix.mulVec, dotProduct, hZ, Matrix.of_apply, Pi.zero_apply] at this
    rw [Finset.sum_apply, Finset.sum_filter, Pi.zero_apply]
    refine Eq.trans ?_ this
    apply Finset.sum_congr rfl
    intro i _
    rw [hind l i]
    split_ifs <;> simp
  · intro l
    obtain ⟨_, _, hb⟩ := hGs l
    calc (Finset.univ.filter (fun i => part i = l)).card
        = ∑ i, (G l i).natAbs := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro i _
          rw [hind l i]; split_ifs <;> simp
      _ ≤ _ := hb
end IDPDilation.ZSAux
end
theorem solution {d k : ℕ} (B : ℕ) (z : Fin k → Fin d → ℤ) (hz : ∀ i j, |z i j| ≤ (B : ℤ))
    (hsum : ∑ i, z i = 0) :
    ∃ (c : ℕ) (part : Fin k → Fin c), (∀ l, ∑ i ∈ Finset.univ.filter (fun i => part i = l), z i = 0) ∧
      ∀ l, (Finset.univ.filter (fun i => part i = l)).card ≤ (2 * d * B + 1) ^ d :=
  IDPDilation.ZSAux.zero_sum_partition B z hz hsum
