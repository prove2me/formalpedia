-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.ParamLP.locEl_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:20:13.739123+00:00
-- url     : https://prove2.me/submissions/a9a0a3ec-5b77-4a22-a32c-015241aeaed4

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_71.hex_36.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PParamL
import Theorems.hex_79.hex_52.Thm_CompanionTheory_Rg_BcB_G3_ParamLP_tw_symm
import Theorems.hex_a1.hex_09.Thm_CompanionTheory_Rg_BcB_G3_ParamLP_tw_trans
import Theorems.hex_3a.hex_ac.Thm_CompanionTheory_Rg_BcB_G3_ParamLP_locEl_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.ParamLP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace CompanionTheory.Rg.BcB.G3.ParamLP
theorem _root_.solution (hU : Unr E) (n : ℕ) (w : Pl E) {z z' : GL (Fin n) E} (h : ∃ g, z' = g⁻¹ * z * thE E n g)
    (yw : GLw n w) :
    (∃ g, locEl n w z = g⁻¹ * yw * thL n w g) ↔ ∃ g, locEl n w z' = g⁻¹ * yw * thL n w g := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨k, hk⟩ := locEl_tw hU n w z g
  rw [hk]
  constructor
  · intro hz
    exact tw_trans _ ⟨k, rfl⟩ hz
  · intro hz
    exact tw_trans _ (tw_symm _ ⟨k, rfl⟩) hz
end CompanionTheory.Rg.BcB.G3.ParamLP
