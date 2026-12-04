-- Prove2me | solution 1 for GlobalTheory.PlacePair.isConjPl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:24:20.554815+00:00
-- url     : https://prove2.me/submissions/e7c7de3a-68f1-469e-b72b-af4d2c6a0c90

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_11.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapRealSubfieldEqIffEqOrIsConjPlace
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_PlacePair_hostConj_eq
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlacePair
namespace GlobalTheory.PlacePair
theorem _root_.solution (D : D7) (P P' : PlE D.host) :
    IsConjPl D.host P P' ↔
      ∀ x : 𝓞 D.host.E, x ∈ P.asIdeal ↔ IsCMField.ringOfIntegersComplexConj D.host.E x ∈ P'.asIdeal := by
  constructor
  · intro h x
    exact h x _ (by rw [IsCMField.coe_ringOfIntegersComplexConj, hostConj_eq])
  · intro h x y hxy
    have : y = IsCMField.ringOfIntegersComplexConj D.host.E x := by
      apply RingOfIntegers.ext
      rw [hxy, hostConj_eq, IsCMField.coe_ringOfIntegersComplexConj]
    rw [this]; exact h x
end GlobalTheory.PlacePair
