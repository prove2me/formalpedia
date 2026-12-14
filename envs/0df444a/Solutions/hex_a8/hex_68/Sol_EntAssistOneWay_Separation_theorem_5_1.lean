-- Prove2me | solution 1 for EntAssistOneWay.Separation.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:54:37.322926+00:00
-- url     : https://prove2.me/submissions/387be90a-a421-4217-82c1-9110cab772f4

import Definitions.hex_2d.hex_f2.Def_EntAssistOneWay_Separation_GroupProblems

open scoped BigOperators ComplexOrder
open Classical
set_option autoImplicit false

open EntAssistOneWay.Separation

namespace P2M_a868251c

abbrev S' (r : ℕ) := ZMod 2 × ShiftSpace r

abbrev W (G : Type) [Group G] (r : ℕ) :=
  SemidirectProduct (S' r → G) (Multiplicative (S' r)) (shiftAction G (S' r))

noncomputable instance instFintypeW (G : Type) [Group G] [Fintype G] (r : ℕ) :
    Fintype (W G r) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def conjHom {G : Type} [Group G] {r : ℕ} (f : S' r → G) : Multiplicative (S' r) →* W G r :=
  (MulAut.conj (SemidirectProduct.inl f : W G r)).toMonoidHom.comp SemidirectProduct.inr

lemma conjHom_apply {G : Type} [Group G] {r : ℕ} (f : S' r → G) (t : Multiplicative (S' r)) :
    conjHom f t = ⟨fun x => f x * (f (x + Multiplicative.toAdd t))⁻¹, t⟩ := by
  have h : conjHom f t = SemidirectProduct.inl f * SemidirectProduct.inr t *
      (SemidirectProduct.inl f)⁻¹ := rfl
  rw [h]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    funext x
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.mul_right]
    simp [shiftAction, shiftAut]
  · simp

lemma conjHom_injective {G : Type} [Group G] {r : ℕ} (f : S' r → G) :
    Function.Injective (conjHom f) := by
  intro t1 t2 h
  have := congrArg SemidirectProduct.right h
  simpa [conjHom_apply] using this

lemma card_W (G : Type) [Group G] [Fintype G] (r : ℕ) :
    Fintype.card (W G r) = 2 ^ (r + 1) * Fintype.card G ^ (2 ^ (r + 1)) := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_multiplicative, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_succ]
  ring

lemma add_self_shift {r : ℕ} (s : ShiftSpace r) : s + s = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (s i)

end P2M_a868251c

open P2M_a868251c in
theorem solution (G : Type) [Group G] [Fintype G] (r : ℕ) (hr : 1 ≤ r) :
    ∃ (H : Type) (gH : Group H) (fH : Fintype H),
      letI := gH
      letI := fH
      Fintype.card H = 2 ^ (r + 1) * Fintype.card G ^ (2 ^ (r + 1)) ∧
      ∃ (X : ShiftAlice G r → SmallSubgroup H (2 ^ (r + 1)))
        (Y : ShiftBob G r → H),
        ∀ a b, shiftEq r a b = membership H (2 ^ (r + 1)) (X a) (Y b) := by
  refine ⟨W G r, inferInstance, instFintypeW G r, ?_⟩
  show _ ∧ _
  refine ⟨card_W G r, ?_⟩
  let fA : ShiftAlice G r → (S' r → G) := fun a x => if x.1 = 0 then a.1 x.2 else (a.2 x.2)⁻¹
  let K : ShiftAlice G r → Subgroup (W G r) := fun a => Subgroup.map (conjHom (fA a)) ⊤
  have hK : ∀ a, Nat.card (K a) ≤ 2 ^ (r + 1) := by
    intro a
    have h1 : Nat.card (K a) = Nat.card (⊤ : Subgroup (Multiplicative (S' r))) :=
      Subgroup.card_map_of_injective (conjHom_injective (fA a))
    rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ, mul_comm]
  let Yf : ShiftBob G r → W G r := fun b =>
    ⟨fun x => if x.1 = 0 then b.1 x.2 else (b.1 (x.2 + b.2))⁻¹, Multiplicative.ofAdd (1, b.2)⟩
  refine ⟨fun a => ⟨K a, hK a⟩, Yf, ?_⟩
  intro a b
  unfold shiftEq membership
  rw [decide_eq_decide]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · intro hab
    refine Subgroup.mem_map.mpr ⟨Multiplicative.ofAdd (1, b.2), Subgroup.mem_top _, ?_⟩
    rw [conjHom_apply]
    apply SemidirectProduct.ext
    · funext x
      obtain ⟨e, y⟩ := x
      have he : e = 0 ∨ e = 1 := by
        have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact this e
      rcases he with rfl | rfl
      · simp [fA, Yf, h10, hab y]
      · have h2 := hab (y + b.2)
        rw [add_assoc, add_self_shift, add_zero] at h2
        simp [fA, Yf, h10, h11, ← h2]
    · rfl
  · intro hmem
    obtain ⟨t, -, ht⟩ := Subgroup.mem_map.mp hmem
    rw [conjHom_apply] at ht
    have hr' := congrArg SemidirectProduct.right ht
    have hl := congrArg SemidirectProduct.left ht
    simp only at hr' hl
    subst hr'
    intro y
    have := congrFun hl (0, y)
    simpa [fA, Yf, h10] using this
