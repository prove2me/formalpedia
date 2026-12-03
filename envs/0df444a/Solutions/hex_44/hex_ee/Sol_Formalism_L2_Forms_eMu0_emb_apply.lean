-- Prove2me | solution 1 for Formalism.L2.Forms.eMu0_emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:06.009892+00:00
-- url     : https://prove2.me/submissions/442d5ee4-c7b3-4afb-a663-e15c9cd8f7ca

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_d0.hex_b1.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCJoint
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4d.hex_d7.Thm_Formalism_L2_Herm_heq_apply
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
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
namespace Formalism.L2.Forms
theorem _root_.solution (Tw : TwForms D) (u : D.what₂.Word) (j : ℕ) (hj : j ≤ D.R.m) (x : ((D.fm u).lat j).V)
    (c : (D.mem u).C.cls j) (y : (D.mem u).C.Y j) :
    (Tw.fm u D.what₂.mu0).emb j (Tw.eMu0 u j hj x) (Formalism.L2.Herm.clsCast D u j c) (Formalism.L2.Herm.yCast D u j y) = (D.fm u).emb j x c y :=
  Formalism.L2.Herm.heq_apply (D.memberColumns_twistedChain_base u) j _ _ (Tw.eMu0_emb u j hj x) c y
end Formalism.L2.Forms
