-- Prove2me | solution 1 for Formalism.L2.Forms.twisted_embedding_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:29:13.53515+00:00
-- url     : https://prove2.me/submissions/73a1bd7a-e918-4123-b3c2-58b7d3b4cff6

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_38.hex_90.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJ
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2 Formalism.L2.Forms
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
namespace Formalism.L2.Forms
theorem _root_.solution (Tw : TwForms D) (T : Formalism.L2.Herm.TwChTied D inQ) (u : D.what₂.Word) (μ : D.what₂.Tup) (x : ((D.fm u).lat 0).V)
    (c : (D.mem u).C.cls 0) (y : (D.mem u).C.Y 0) :
    (Tw.fm u μ).emb 0 (Tw.e0 u μ x) (T.eCls0 u μ c) (T.eY u μ 0 (Nat.zero_le _) y) = (D.fm u).emb 0 x c y := by
  rw [Tw.embed_mul_block_embedding, T.twisted_character_eq]
end Formalism.L2.Forms
