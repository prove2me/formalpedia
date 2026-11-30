-- Prove2me | solution 1 for Formalism.BasicNotions.InLoc.inf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:08.127864+00:00
-- url     : https://prove2.me/submissions/7f322ecc-407a-44d5-bffd-9796b29ebde6

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace InLoc
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) (x : V) :
    InLoc w (A ⊓ B) x ↔ InLoc w A x ∧ InLoc w B x := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨⟨s, hs, h1⟩, ⟨s, hs, h2⟩⟩
  · rintro ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩
    refine ⟨s * t, fun h => (w.isPrime.mem_or_mem h).elim hs ht, ?_, ?_⟩
    · rw [mul_comm, mul_smul]; exact A.smul_mem _ h1
    · rw [mul_smul]; exact B.smul_mem _ h2
end InLoc
end Formalism.BasicNotions
