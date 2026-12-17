-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.b_val_det_of_Tj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:00.398097+00:00
-- url     : https://prove2.me/submissions/d8ba2213-94b7-4bc9-a734-2c25d53b8f76

import Definitions.hex_de.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatDefs
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetCoverMatrixValuationOne
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlace
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
import Definitions.hex_bc.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatB
import Theorems.hex_e1.hex_6f.Thm_GlobalTheory_GLintCover_det_v
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_57.hex_9a.Thm_GlobalTheory_SphGal_det_diagJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.RS
theorem _root_.solution {m : ℕ} {w : Pl E} {ϖ : w.adicCompletion E} {g : GLw m w} {i : ℕ} (hi : i ≤ m)
    (h : Tj ℂ m (Ov E w) ϖ i g ≠ 0) :
    Valued.v (g : Matrix (Fin m) (Fin m) (w.adicCompletion E)).det = Valued.v ϖ ^ i := by
  obtain ⟨x, hx, y, hy, e⟩ := Set.mem_of_indicator_ne_zero h
  rw [e, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, GlobalTheory.GLintCover.det_v hx, GlobalTheory.GLintCover.det_v hy,
    GlobalTheory.SphGal.det_diagJ ϖ hi, map_pow, one_mul, mul_one]
end PositivityTheory.Rg.BcB.F.RS
