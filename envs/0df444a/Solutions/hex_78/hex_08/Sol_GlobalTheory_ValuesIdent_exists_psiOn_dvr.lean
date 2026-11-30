-- Prove2me | solution 1 for GlobalTheory.ValuesIdent.exists_psiOn_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:20:35.879868+00:00
-- url     : https://prove2.me/submissions/50488355-e88d-4d54-be91-3bdcf02820d6

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_78.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnesses
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvr
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_f8.hex_3c.Thm_GlobalTheory_PsiSpread_exists_extends
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_PsiSpread_nonempty_psiOn
import Theorems.hex_aa.hex_74.Thm_GlobalTheory_WitnessData_exists_generic_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ValuesIdent
open GlobalTheory.ArcPull (om pmaps_om mul_push)
namespace GlobalTheory.ValuesIdent
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegPre V) :
    ∃ W : (Spec (CommRingCat.of V)).Opens, genericPoint (Spec (CommRingCat.of V)) ∈ W ∧ Nonempty (PsiOn D W) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨z⟩ : Nonempty (TK V).left := inferInstanceAs (Nonempty (PrimeSpectrum (FractionRing V)))
  let W : (Spec (CommRingCat.of V)).Opens := PrimeSpectrum.basicOpen ϖ
  have hW : genericPoint (Spec (CommRingCat.of V)) ∈ W := by
    rw [genericPoint_eq_bot_of_affine]
    exact hϖ.ne_zero
  have key : ∀ x ∈ W, x = genericPoint (Spec (CommRingCat.of V)) := fun x hx => by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    by_contra h
    have hm : (PrimeSpectrum.asIdeal x).IsMaximal := Ring.DimensionLEOne.maximalOfPrime h (PrimeSpectrum.isPrime x)
    exact hx (by
      show ϖ ∈ PrimeSpectrum.asIdeal x
      rw [IsLocalRing.eq_maximalIdeal hm]; exact hϖ.not_isUnit)
  obtain ⟨g, hg⟩ := WitnessData.exists_generic_lift hW
  let κ : TK V ⟶ TW W := Over.homMk g hg
  refine ⟨W, hW, PsiSpread.nonempty_psiOn D κ fun χ => ?_⟩
  obtain ⟨U, hU, ext⟩ := PsiSpread.exists_extends D χ z
  refine ext W (fun x hx => ?_) κ
  rw [key x hx]
  exact ((genericPoint_spec (Spec (CommRingCat.of V))).mem_open_set_iff U.isOpen).2 ⟨_, trivial, hU⟩
end GlobalTheory.ValuesIdent
