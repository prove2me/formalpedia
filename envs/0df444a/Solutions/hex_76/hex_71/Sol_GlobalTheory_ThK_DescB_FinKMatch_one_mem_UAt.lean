-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.FinKMatch.one_mem_UAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:40:45.373575+00:00
-- url     : https://prove2.me/submissions/7d8bf10a-ab9b-4161-9c7b-d88abeb5dcc7

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_0e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSchwartzPairingSymmetric
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_20.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStable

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.FinKMatch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace GlobalTheory.ThK.DescB.FinKMatch
theorem _root_.solution {n : ℕ} (Y : Spc F E n) {R' : Type} [Zero R'] (ev : AF F → R') : (1 : UA σ Y.J) ∈ UAt σ Y ev :=
  fun u _ => by
    show u • ((1 : UA σ Y.J).1.1 - 1) = 0
    rw [show (1 : UA σ Y.J).1.1 = 1 from rfl, sub_self, smul_zero]
end GlobalTheory.ThK.DescB.FinKMatch
