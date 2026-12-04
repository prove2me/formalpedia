-- Prove2me | solution 1 for GlobalTheory.Published.kFiniteVectorsSmooth_hyp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:42.265253+00:00
-- url     : https://prove2.me/submissions/d3afd716-13c8-426e-a07f-16f01b9ccabc

import Mathlib
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
import Theorems.hex_c8.hex_8b.Thm_GlobalTheory_RealInd_isIrrAdm_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) :
    GlobalTheory.RealInd.IsAdmRep ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
      GlobalTheory.GKModule.kFinVec ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) = ⊤ :=
  ⟨(GlobalTheory.RealInd.isIrrAdm_det ε).2.1, eq_top_iff.2 fun _ _ => ⟨⊤, inferInstance, trivial, fun _ _ _ _ => trivial⟩⟩
end GlobalTheory.Published
