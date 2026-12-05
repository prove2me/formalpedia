-- Prove2me | solution 1 for WeilConjectures.Etale.affineCurve_pic_torsion_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:33:25.562171+00:00
-- url     : https://prove2.me/submissions/e49b4d5e-3a96-4b7c-afca-faff66b30f2d

import Mathlib
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Theorems.hex_7e.hex_a4.Thm_WeilConjectures_PoincareDuality_exists_smooth_compactification
import Theorems.hex_ff.hex_24.Thm_WeilConjectures_Etale_affineCurve_pic_restriction_of_excision
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineCurve_pic_torsion_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

private theorem finite_nTorsion_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : A →+ B) (hψ : ∀ b, ∃ a, ψ a = b) (n : ℕ) (hn : 0 < n)
    (hA : Finite {a : A // n • a = 0}) (hK : ψ.ker.FG) :
    Finite {b : B // n • b = 0} := by
  classical
  let N : AddSubgroup ψ.ker := (nsmulAddMonoidHom (α := ψ.ker) n).range
  have hKfg : AddGroup.FG ψ.ker := (AddGroup.fg_iff_addSubgroup_fg ψ.ker).2 hK
  have hQfg : AddGroup.FG (ψ.ker ⧸ N) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective N)
  have hQ : Finite (ψ.ker ⧸ N) := by
    refine AddCommGroup.finite_of_fg_isAddTorsion _ fun q ↦ ?_
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨k, rfl⟩
  let a : B → A := fun b ↦ Classical.choose (hψ b)
  have ha : ∀ b, ψ (a b) = b := fun b ↦ Classical.choose_spec (hψ b)
  have hmem : ∀ b : {b : B // n • b = 0}, n • a b ∈ ψ.ker := fun b ↦ by
    rw [AddMonoidHom.mem_ker, map_nsmul, ha]
    exact b.2
  let Θ : {b : B // n • b = 0} → ψ.ker ⧸ N := fun b ↦ QuotientAddGroup.mk ⟨n • a b, hmem b⟩
  have : Nonempty {b : B // n • b = 0} := ⟨⟨0, smul_zero n⟩⟩
  let rep : ψ.ker ⧸ N → {b : B // n • b = 0} := fun q ↦ Classical.epsilon (fun b ↦ Θ b = q)
  have hrep : ∀ b, Θ (rep (Θ b)) = Θ b := fun b ↦
    Classical.epsilon_spec (p := fun b' ↦ Θ b' = Θ b) ⟨b, rfl⟩
  have hδ : ∀ b : {b : B // n • b = 0}, (b : B) - rep (Θ b) ∈
      Set.range (fun x : {x : A // n • x = 0} ↦ ψ x) := by
    intro b
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem).1 (hrep b)
    have hk' : n • (k : A) = n • a (rep (Θ b)) - n • a b := congrArg Subtype.val hk
    refine ⟨⟨a b - a (rep (Θ b)) + k, ?_⟩, ?_⟩
    · rw [smul_add, smul_sub, hk']
      abel
    · change ψ (a b - a (rep (Θ b)) + k) = _
      rw [map_add, map_sub, ha, ha, AddMonoidHom.mem_ker.1 k.2, add_zero]
  have hS : Finite (Set.range (fun x : {x : A // n • x = 0} ↦ ψ x)) :=
    (Set.finite_range _).to_subtype
  refine Finite.of_injective (fun b ↦ (Θ b,
    (⟨(b : B) - rep (Θ b), hδ b⟩ : Set.range (fun x : {x : A // n • x = 0} ↦ ψ x)))) ?_
  intro b b' h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Subtype.ext (sub_left_injective h2)

open WeilConjectures WeilConjectures.Etale in

/-- The $n$-torsion of the Picard group of an affine smooth curve is finite -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) (hn0 : n ≠ 0) (hn : (n : k) ≠ 0) :
    Finite {x : (Gm X).H 1 // n • x = 0} := by
  obtain ⟨C, d, hd, hs, hC, ι, hι, hfac, -⟩ :=
    WeilConjectures.PoincareDuality.exists_smooth_compactification c
  obtain ⟨-, -, hψs, hψk⟩ := WeilConjectures.Etale.affineCurve_pic_restriction_of_excision d ι
  let := ffAlg d
  have := WeilConjectures.isCurveOver_functionField d
  have hfg := exists_transcendental_finiteDimensional d
  have h5 := (AlgebraicCurve.Pic0.finite_and_card_torsion_le_of_natCast_ne_zero k C.functionField
    hfg n hn0 hn).1
  exact finite_nTorsion_of_surjective _ (fun x ↦ hψs x) n (Nat.pos_of_ne_zero hn0) h5 hψk
end

end
