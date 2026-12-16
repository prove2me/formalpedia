-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ExtOfEmb.powAbv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:16.053994+00:00
-- url     : https://prove2.me/submissions/a6194525-c779-458d-9aa3-96e1ff54ed66

import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ExtOfEmb
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K]
namespace GlobalTheory.TrueGeo.ExtOfEmb
theorem _root_.solution (ι : K →+* ℂ_[p]) (c : ℝ) (hc : 0 < c) (x : K) : powAbv ι c hc x = ‖ι x‖ ^ c := rfl
end GlobalTheory.TrueGeo.ExtOfEmb
