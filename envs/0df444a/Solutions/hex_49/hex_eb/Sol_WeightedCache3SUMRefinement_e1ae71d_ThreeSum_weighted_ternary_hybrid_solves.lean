-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.weighted_ternary_hybrid_solves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T01:50:15.32098+00:00
-- url     : https://prove2.me/submissions/78e0e6e1-5f73-443c-a8ed-d7bd9bd10c44

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_5c.hex_fb.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryProfileFastExecution
import Definitions.hex_b6.hex_9a.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryFinalSolver
import Theorems.hex_0c.hex_46.Thm_ThreeSum_TernarySolverEndBridge_hybrid_solves
import Theorems.hex_bd.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalConcreteProfile_Profile_fastExecution


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum
open Light WeightedGlobalConcreteProfile
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum
theorem _root_.solution {κ : ℕ} (P : Profile κ) :
    Solves s3Task P.hybridProgram P.hybridMain P.hybridTime P.hybridNeed :=
  TernarySolverEndBridge.hybrid_solves P.fastExecution
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum
