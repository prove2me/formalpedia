-- Prove2me | solution 1 for GlobalTheory.LvT.Inh.mem_latB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:59:44.98448+00:00
-- url     : https://prove2.me/submissions/bd344134-cfb4-4eb8-8f87-459b4ce28dca

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
namespace GlobalTheory.LvT.Inh
theorem _root_.solution {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (B : HeightOneSpectrum (𝓞 K) → GL ι K) (x : ι → K) :
    x ∈ latB B ↔ ∀ Q a, ((((B Q)⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) a ∈ valO Q :=
  Iff.rfl
end GlobalTheory.LvT.Inh
