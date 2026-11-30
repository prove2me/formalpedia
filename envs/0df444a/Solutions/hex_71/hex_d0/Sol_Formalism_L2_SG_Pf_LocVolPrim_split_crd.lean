-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.split_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:12.959598+00:00
-- url     : https://prove2.me/submissions/779b0689-798d-48f0-ab1f-c4e24d49541d

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_fc.hex_5f.Thm_Formalism_L2_SG_Pf_LocVolPrim_aa_corr
import Theorems.hex_fc.hex_c0.Thm_Formalism_L2_SG_Pf_LocVolPrim_aainv_corr
import Theorems.hex_8d.hex_8a.Thm_Formalism_L2_SG_Pf_LocVolPrim_sup_corr
import Theorems.hex_60.hex_fd.Thm_Formalism_L2_SG_Pf_LocVolPrim_latSpan_corr
import Theorems.hex_1c.hex_b8.Thm_Formalism_L2_SG_Pf_LocVolPrim_mem_LbC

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
theorem _root_.solution (w : D.what₂.Word) :
    X.B.I.L = PI.LocFramePrim.latSpan
        (fun a : Fin D.R.rS => PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ)))) (frameOf X w).e ⊔
      LbC X ⊔ PI.LocFramePrim.latSpan
        (fun a : Fin D.R.rS => (PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ))))⁻¹) (frameOf X w).f := by
  ext y
  rw [X.L_eq y]
  change cinv X y ∈ (VS D).L0 ↔ _
  rw [X.Lam_split]
  symm
  exact sup_corr X (fun y => sup_corr X (fun y => latSpan_corr X _ _ (aa_corr X) X.eX y)
    (fun y => mem_LbC X y) y) (fun y => latSpan_corr X _ _ (aainv_corr X) X.fY y) y
end Formalism.L2.SG.Pf.LocVolPrim
