-- Prove2me | solution 1 for Formalism.L2.Forms.twisted_embedding_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:47.424104+00:00
-- url     : https://prove2.me/submissions/4e95523e-46c0-4044-a972-9a5140433f86

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_38.hex_90.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJ
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Theorems.hex_b2.hex_16.Thm_Formalism_L2_Forms_twisted_embedding_level_zero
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
theorem _root_.solution (Tw : TwForms D) (T : Formalism.L2.Herm.TwChTied D inQ) (F : ∀ u, FormsTied D u) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) (z : Fr D 0 (Nat.zero_le _)) :
    (Tw.fm u μ).emb 0 (Tw.e0 u μ x) (T.eCls0 u μ c) ((twY T F u μ 0 (Nat.zero_le _)).symm z) =
      (D.fm u).emb 0 x c (((F u).val 0 (Nat.zero_le _)).eY.symm z) :=
  twisted_embedding_level_zero Tw T u μ x c _
end Formalism.L2.Forms
