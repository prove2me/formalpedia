-- Prove2me | solution 1 for PNPMission.nae_gadget_value
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:34:20.305159+00:00
-- url     : https://prove2.me/submissions/b283884e-062f-4d6f-837a-63b9004f956e

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem pnp_gadget : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by
  decide

theorem pnp_block_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) (i : Fin m) :
    xiBlockVal Φ sg τ i =
      let x := litVal (restrict τ) (Φ i).1
      let y := litVal (restrict τ) (Φ i).2.1
      let z := litVal (restrict τ) (Φ i).2.2
      let a := τ (Sum.inr (i, 0)); let b := τ (Sum.inr (i, 1)); let c := τ (Sum.inr (i, 2))
      ((a ^^ sg i 0) || (x ^^ y)).toNat + ((b ^^ sg i 1) || (y ^^ z)).toNat +
        ((c ^^ sg i 2) || (z ^^ x)).toNat +
        ((!(c ^^ sg i 2)) || ((a ^^ sg i 0) ^^ (b ^^ sg i 1))).toNat := by
  simp only [xiBlockVal, xiBlock, gadgetClauses, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, xorOrClause, litVal, liftLit, freshLit, restrict]
  have : ∀ u v : Bool, (u ^^ !v) = !(u ^^ v) := by decide
  rw [this]; ring

theorem pnp_nae_eq {V : Type*} (σ : V → Bool) (c : Clause V) :
    (if litVal σ c.1 = litVal σ c.2.1 ∧ litVal σ c.2.1 = litVal σ c.2.2 then 3 else 4)
      = 3 + naeClause σ c := by
  unfold naeClause; split_ifs <;> rfl

theorem pnp_block_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) (i : Fin m) :
    xiBlockVal Φ sg τ i ≤ 3 + naeClause (restrict τ) (Φ i) := by
  rw [pnp_block_eq, ← pnp_nae_eq]
  exact (pnp_gadget _ _ _ _ _ _).1 _ _ _

theorem pnp_xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by
  unfold xiVal naeVal
  calc ∑ i, xiBlockVal Φ sg τ i ≤ ∑ i : Fin m, (3 + naeClause (restrict τ) (Φ i)) :=
        Finset.sum_le_sum fun i _ => pnp_block_le Φ sg τ i
    _ = 3 * m + ∑ i : Fin m, naeClause (restrict τ) (Φ i) := by
        rw [Finset.sum_add_distrib]; simp [mul_comm]

theorem pnp_exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by
  classical
  have hw := fun i : Fin m => (pnp_gadget (litVal σ (Φ i).1) (litVal σ (Φ i).2.1)
    (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2)).2
  choose a b c habc using hw
  let τ : Target V m → Bool := fun t => match t with
    | Sum.inl v => σ v
    | Sum.inr (i, j) => if j = 0 then a i else if j = 1 then b i else c i
  refine ⟨τ, rfl, ?_⟩
  unfold xiVal naeVal
  calc ∑ i, xiBlockVal Φ sg τ i = ∑ i : Fin m, (3 + naeClause σ (Φ i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hr : restrict τ = σ := rfl
        rw [pnp_block_eq, ← pnp_nae_eq, hr]
        simpa [τ] using habc i
    _ = 3 * m + ∑ i : Fin m, naeClause σ (Φ i) := by
        rw [Finset.sum_add_distrib]; simp [mul_comm]

theorem pnp_naeVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    naeVal Φ σ ≤ m := by
  unfold naeVal
  calc ∑ i : Fin m, naeClause σ (Φ i) ≤ ∑ _i : Fin m, 1 :=
        Finset.sum_le_sum fun i _ => by unfold naeClause; split_ifs <;> omega
    _ = m := by simp

theorem pnp_opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : NaeOpt Φ o) : XiOpt Φ sg (3 * m + o) := by
  obtain ⟨⟨σ, hσ⟩, hub⟩ := ho
  constructor
  · obtain ⟨τ, -, hτ⟩ := pnp_exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := pnp_xiVal_le Φ sg τ
    have h2 : naeVal Φ (restrict τ) ≤ o := hub ⟨_, rfl⟩
    omega

theorem pnp_ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ)
    (ho : NaeOpt Φ o) (hO : XiOpt Φ sg O) (hσ : ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ)) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (xiVal Φ sg τ : ℚ) := by
  obtain ⟨τ, hr, hτ⟩ := pnp_exists_extension Φ sg σ
  refine ⟨τ, hr, ?_⟩
  have hO' : O = 3 * m + o := (hO.unique (pnp_opt_identity Φ sg ho))
  have hom : o ≤ m := by
    obtain ⟨⟨σ', hσ'⟩, -⟩ := ho
    rw [← hσ']; exact pnp_naeVal_le Φ σ'
  rw [hτ, hO']
  have hom' : (o : ℚ) ≤ m := by exact_mod_cast hom
  have ho0 : (0 : ℚ) ≤ o := by positivity
  push_cast
  nlinarith

theorem pnp_xi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ xiBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  obtain ⟨h1, h2, h3⟩ := hΦ i
  simp only [xiBlock, gadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;>
    simp [Distinct, liftLit, freshLit, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem pnp_distinct_polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := Iff.rfl


theorem solution : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by
  first | exact pnp_gadget .. | exact pnp_gadget | (intros; apply pnp_gadget <;> assumption)
