-- Prove2me | solution 1 for GlobalTheory.KFiMu0.memberForms_stable_of_reference_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:13.679458+00:00
-- url     : https://prove2.me/submissions/9ff3a125-a87b-4e43-aa5a-05ce73dee14b

import Mathlib
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberFormsStableOfReferenceTuple
import Theorems.hex_88.hex_b0.Thm_GlobalTheory_KFiMu0_carries_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.KFiMu0
namespace GlobalTheory.KFiMu0
theorem _root_.solution : ∀ (D : D7) (T : TwForms D) (u : D.what₂.Word), ∀ i < D.R.m,
    (∀ φ ∈ (T.fm u D.what₂.mu0).Fi i, (D.chTw u D.what₂.mu0).K i φ ∈ (T.fm u D.what₂.mu0).Fi (i + 1)) →
    ∀ φ ∈ (D.fm u).Fi i, (D.mem u).C.K i φ ∈ (D.fm u).Fi (i + 1) :=
  fun D T u i hi H => carries_one (D.memberColumns_twistedChain_base u) (D.fm u) (T.fm u D.what₂.mu0) (T.eMu0 u) (T.eMu0_emb u) i hi H
end GlobalTheory.KFiMu0
