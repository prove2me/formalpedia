-- Prove2me | solution 2 for GlobalTheory.FinTrig.add_mem_adelicVectorsZeroArchimedean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:24.920674+00:00
-- url     : https://prove2.me/submissions/3eede9c3-2665-41e5-8d64-f26ab1253f32

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
namespace GlobalTheory.FinTrig
theorem _root_.solution {q q' : κ → AF F} (h : q ∈ Q0) (h' : q' ∈ Q0) : q + q' ∈ Q0 := fun i => by
  have e : evI F ((q + q') i) = evI F (q i) + evI F (q' i) :=
    map_add (InfiniteAdeleRing.ringEquiv_mixedSpace F) (q i).1 (q' i).1
  rw [e, h i, h' i, add_zero]
end GlobalTheory.FinTrig
