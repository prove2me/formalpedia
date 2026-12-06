-- Prove2me | solution 1 for GlobalTheory.ThKTorusLatSum.place_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:21:06.052098+00:00
-- url     : https://prove2.me/submissions/7f8c61e7-d9f3-41b4-949f-b886f73f3b8d

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorusLatSum
theorem _root_.solution (w : InfinitePlace F) (m : ℕ) (x : F) : w ((m : F) * x) = m * w x := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, map_mul, map_natCast, norm_mul,
    Complex.norm_natCast]
end GlobalTheory.ThKTorusLatSum
