-- Prove2me | solution 1 for GlobalTheory.SeeMatchOnto.fmat_eq_of_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:26.285871+00:00
-- url     : https://prove2.me/submissions/ebde59a4-bc3f-4d88-b79d-c9bba4f209f8

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Theorems.hex_f3.hex_a7.Thm_GlobalTheory_SeeMatchOnto_ofHAFin_eq
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeMatchOnto
open scoped TensorProduct
open Matrix Formalism.L2.SG.AdBridge
namespace GlobalTheory.SeeMatchOnto
theorem _root_.solution (I : AutInst) (e : I.GA ≃ₜ* HAd I) (hB : IsBridge I e) (x : I.GA) (z : HAd I)
    (hz : e x = z) : I.fmat x.2 =
      ((hmat I z).map (Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sndA I.F) (AlgHom.id I.F I.E))).map
        (Algebra.TensorProduct.comm I.F (Formalism.MainNotions.S.Af I.F) I.E) := by
  rw [(hB x).2, hz, ofHAFin_eq]
end GlobalTheory.SeeMatchOnto
