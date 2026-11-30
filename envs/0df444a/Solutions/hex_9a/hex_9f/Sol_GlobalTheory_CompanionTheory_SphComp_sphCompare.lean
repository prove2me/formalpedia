-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphComp.sphCompare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:20:36.113718+00:00
-- url     : https://prove2.me/submissions/6ef88065-6bc2-4c1e-ae77-a8e20e44d8ef

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_f6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormHeckeVecDosetInd
import Theorems.hex_5f.hex_64.Thm_GlobalTheory_CompanionTheory_SphComp_form_heckeVec_dosetInd
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_07.hex_fc.Thm_Formalism_UG_P_isCommensurated_integral_unitary_of_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphComp
namespace GlobalTheory.CompanionTheory.SphComp
theorem _root_.solution : PositivityTheory.SphericalProduct.SphCompare := by
  intro L _ _ ϖ σ q n hU V _ _ ρ α v₀ hv l hl g
  have hK := Formalism.UG.P.isCommensurated_integral_unitary_of_unramified hU n
  have e := congrArg l (hv.2.2 _ (Formalism.UG.Final.DosetIndMem _ (KU σ n) ℂ g))
  rw [map_smul, smul_eq_mul, form_heckeVec_dosetInd hK ρ hv.2.1 l hl g] at e
  exact e
end GlobalTheory.CompanionTheory.SphComp
