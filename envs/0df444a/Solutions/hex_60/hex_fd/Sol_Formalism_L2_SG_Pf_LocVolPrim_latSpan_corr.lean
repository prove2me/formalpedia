-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.latSpan_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:41:21.631631+00:00
-- url     : https://prove2.me/submissions/3994a3cb-2673-43b8-9aba-e8fadb2176d5

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_a6.hex_b6.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_symm
import Theorems.hex_84.hex_3f.Thm_Formalism_L2_SG_Pf_LocVolPrim_cinv_crd
import Theorems.hex_05.hex_f1.Thm_Formalism_L2_SG_Pf_LocVolPrim_crd_smul
import Theorems.hex_d5.hex_d8.Thm_Formalism_L2_SG_Pf_LocVolPrim_span_corr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution {r : ℕ} (aa : Fin r → FractionalIdeal (𝓞 X.B.I.E)⁰ X.B.I.E)
    (aa2 : Fin r → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (h : ∀ a, CorrFI X.ιE (aa a) (aa2 a))
    (w : Fin r → (VS D).V) (y : Fin X.B.I.n → X.B.I.E) :
    y ∈ PI.LocFramePrim.latSpan aa (fun a => crd X (w a)) ↔ cinv X y ∈ latSpanS aa2 w := by
  unfold PI.LocFramePrim.latSpan latSpanS
  refine span_corr X _ _ ?_ ?_ y
  · rintro _ ⟨a, x, hx, rfl⟩
    exact ⟨a, X.ιE x, (h a x).1 hx, by rw [cinv_smul, cinv_crd]⟩
  · rintro _ ⟨a, x, hx, rfl⟩
    exact ⟨a, X.ιE.symm x, (corr_symm X.ιE (h a) x).2 hx, crd_smul X x (w a)⟩
end Formalism.L2.SG.Pf.LocVolPrim
