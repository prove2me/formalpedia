-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.sup_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:47:13.996843+00:00
-- url     : https://prove2.me/submissions/50858955-b911-48ef-929d-36b5be24cff4

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_84.hex_3f.Thm_Formalism_L2_SG_Pf_LocVolPrim_cinv_crd
import Theorems.hex_3e.hex_ae.Thm_Formalism_L2_SG_Pf_LocVolPrim_crd_cinv
import Theorems.hex_3c.hex_52.Thm_Formalism_L2_SG_Pf_LocVolPrim_crd_add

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
theorem _root_.solution {A B : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E)} {A2 B2 : Submodule (𝓞 D.host.E) (VS D).V}
    (hA : ∀ y, y ∈ A ↔ cinv X y ∈ A2) (hB : ∀ y, y ∈ B ↔ cinv X y ∈ B2) (y : Fin X.B.I.n → X.B.I.E) :
    y ∈ A ⊔ B ↔ cinv X y ∈ A2 ⊔ B2 := by
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨cinv X a, (hA a).1 ha, cinv X b, (hB b).1 hb, (cinv_add X a b).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨crd X a, (hA _).2 (by rwa [cinv_crd]), crd X b, (hB _).2 (by rwa [cinv_crd]), ?_⟩
    rw [← crd_add, hab, crd_cinv]
end Formalism.L2.SG.Pf.LocVolPrim
