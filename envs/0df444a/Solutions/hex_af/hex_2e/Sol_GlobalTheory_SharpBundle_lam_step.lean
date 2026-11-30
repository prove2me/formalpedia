-- Prove2me | solution 1 for GlobalTheory.SharpBundle.lam_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:39:25.403886+00:00
-- url     : https://prove2.me/submissions/5fd21225-bc0b-4d49-83d7-df2389d5ae53

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoLinCombLamOfAppellHumbert
import Theorems.hex_c5.hex_30.Thm_GlobalTheory_SharpBundle_hermForm_add_left
import Theorems.hex_eb.hex_7f.Thm_GlobalTheory_SharpBundle_hermForm_swap
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_SharpBundle_ah_step
import Theorems.hex_15.hex_1e.Thm_GlobalTheory_SharpBundle_ah_step_add
import Theorems.hex_c4.hex_4f.Thm_P2M_GlobalTheory_SharpBundle_prod_finset_fin_two__007ef4a51d4a
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory
open GlobalTheory.SharpBundle
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable {u} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.SharpBundle
theorem _root_.solution (h : u.IsAH Hm χ) (j : ULift.{0} (Finset (Fin 2)) → L.ι) (x x' : Fin 2 → Fin g → ℂ) (l : Fin 2 → u.Λ)
    (hx' : ∀ a, x' a = x a + l a)
    (hx : ∀ I, ⊤ ≤ (u.ex (∑ a ∈ I.down, x a)).left ⁻¹ᵁ L.U (j I)) :
    ∏ I : ULift.{0} (Finset (Fin 2)), u.fr (j I) (∑ a ∈ I.down, x a) ^ ((-1 : ℤ) ^ (2 - I.down.card)) =
      Complex.exp (Real.pi * Complex.I * ((hermForm Hm (l 0) (l 1)).im : ℂ) +
        (Real.pi * (hermForm Hm (x 0) (l 1) + hermForm Hm (x 1) (l 0)) +
          Real.pi / 2 * (hermForm Hm (l 0) (l 1) + hermForm Hm (l 1) (l 0)))) *
      ∏ I : ULift.{0} (Finset (Fin 2)), u.fr (j I) (∑ a ∈ I.down, x' a) ^ ((-1 : ℤ) ^ (2 - I.down.card)) := by
  rw [prod_finset_fin_two' fun I => u.fr (j ⟨I⟩) (∑ a ∈ I, x a) ^ ((-1 : ℤ) ^ (2 - I.card)),
    prod_finset_fin_two' fun I => u.fr (j ⟨I⟩) (∑ a ∈ I, x' a) ^ ((-1 : ℤ) ^ (2 - I.card))]
  have c01 : ({0, 1} : Finset (Fin 2)).card = 2 := rfl
  have s01 : ∀ y : Fin 2 → Fin g → ℂ, ∑ a ∈ ({0, 1} : Finset (Fin 2)), y a = y 0 + y 1 := fun y =>
    Finset.sum_pair (by decide)
  have h0 := hx ⟨{0}⟩
  have h1 := hx ⟨{1}⟩
  have h01 := hx ⟨{0, 1}⟩
  simp only [Finset.sum_singleton, s01] at h0 h1 h01
  have e0 := ah_step h (l 0) _ _ h0
  have e1 := ah_step h (l 1) _ _ h1
  have e01 := ah_step_add h (l 0) (l 1) _ _ h01
  have n0 : χ (l 0) ≠ 0 := fun e => by simpa [e] using h.2.2.1 (l 0)
  have n1 : χ (l 1) ≠ 0 := fun e => by simpa [e] using h.2.2.1 (l 1)
  have hs : x 0 + l 0 + (x 1 + l 1) = x 0 + x 1 + l 0 + l 1 := by abel
  simp only [Finset.sum_singleton, s01, Finset.sum_empty, Finset.card_empty, Finset.card_singleton, c01, hx', hs]
  norm_num
  rw [e0, e1, e01]
  have key : Complex.exp (Real.pi * hermForm Hm (x 0 + x 1) (l 0) + Real.pi / 2 * hermForm Hm (l 0) (l 0) +
      (Real.pi * hermForm Hm (x 0 + x 1 + l 0) (l 1) + Real.pi / 2 * hermForm Hm (l 1) (l 1))) =
      Complex.exp (Real.pi * Complex.I * ((hermForm Hm (l 0) (l 1)).im : ℂ) +
        (Real.pi * (hermForm Hm (x 0) (l 1) + hermForm Hm (x 1) (l 0)) +
          Real.pi / 2 * (hermForm Hm (l 0) (l 1) + hermForm Hm (l 1) (l 0)))) *
      Complex.exp (Real.pi * hermForm Hm (x 0) (l 0) + Real.pi / 2 * hermForm Hm (l 0) (l 0)) *
      Complex.exp (Real.pi * hermForm Hm (x 1) (l 1) + Real.pi / 2 * hermForm Hm (l 1) (l 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [hermForm_add_left]
    rw [hermForm_swap h.1 (l 0) (l 1)]
    ring
  rw [key]
  have := Complex.exp_ne_zero (Real.pi * hermForm Hm (x 0) (l 0) + Real.pi / 2 * hermForm Hm (l 0) (l 0))
  have := Complex.exp_ne_zero (Real.pi * hermForm Hm (x 1) (l 1) + Real.pi / 2 * hermForm Hm (l 1) (l 1))
  simp only [mul_inv]
  field_simp
end GlobalTheory.SharpBundle
