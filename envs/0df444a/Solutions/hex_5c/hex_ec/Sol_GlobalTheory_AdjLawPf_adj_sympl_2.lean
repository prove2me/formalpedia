-- Prove2me | solution 2 for GlobalTheory.AdjLawPf.adj_sympl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:18.30202+00:00
-- url     : https://prove2.me/submissions/c81cf8ca-fdff-4666-8a85-a03671feaf83

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAlg
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_7c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacter
import Theorems.hex_9b.hex_29.Thm_GlobalTheory_AdjLawPf_hO_herm
import Theorems.hex_30.hex_07.Thm_GlobalTheory_AdjLawPf_hO_adj
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_0c.hex_23.Thm_GlobalTheory_FinTranslate_hO_herm
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_c7.hex_4d.Thm_GlobalTheory_OrientedHeis_hO_herm
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_PlaceModel_hO_herm
import Theorems.hex_6b.hex_35.Thm_GlobalTheory_SplitScalar_hO_herm
import Theorems.hex_47.hex_2d.Thm_GlobalTheory_WeilVacMove_hO_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.AdjLawPf
variable {D : D7}
namespace GlobalTheory.AdjLawPf
theorem _root_.solution (S T : HSp D) (y y' : WO T S) :
    symplO S T (adjO S T y) (adjO S T y') = -symplO T S y y' := by
  unfold symplO
  rw [hO_adj, ← hO_herm, ← GlobalTheory.DualPairCheck.trace_cA, map_mul, GlobalTheory.DualPairCheck.cA_cA,
    GlobalTheory.DualPairCheck.cA_incA, GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg, map_neg, neg_mul, map_neg]
end GlobalTheory.AdjLawPf
