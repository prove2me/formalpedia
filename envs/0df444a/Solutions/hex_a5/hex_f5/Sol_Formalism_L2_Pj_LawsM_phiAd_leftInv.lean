-- Prove2me | solution 1 for Formalism.L2.Pj.LawsM.phiAd_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:34.064461+00:00
-- url     : https://prove2.me/submissions/4c74623b-9f49-41c8-a0ea-47d241199aaa

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Theorems.hex_91.hex_85.Thm_Formalism_L2_Pj_rdInvG_of_chi
import Theorems.hex_ba.hex_3f.Thm_Formalism_L2_Pj_Core_phiAd_leftInv_of_rdInvG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
namespace LawsM
theorem _root_.solution {D : D7} {T : Core D} (h : LawsM T) {j : ℕ} (hj : InR D j) {σ : T.Q.c.F →+* ℂ}
    (hσ : GoodEmb T.Q.c σ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n) {f : T.R j}
    (hf : f ∈ sec (T.Q.Xo j) T.Q.c a n) :
    ∀ γ ∈ GQ (T.V j σ), ∀ g, T.phiAd j σ a f (γ * g) = T.phiAd j σ a f g :=
  T.phiAd_leftInv_of_rdInvG
    (rdInvG_of_chi (T.U j σ) (h.unf j hj σ hσ) (h.chiTriv j hj σ hσ)) (h.dictU j hj σ hσ)
    (h.muUnit j hj σ hσ) hdn hf
end LawsM
end Formalism.L2.Pj
