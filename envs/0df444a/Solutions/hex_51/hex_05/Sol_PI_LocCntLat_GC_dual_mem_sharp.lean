-- Prove2me | solution 1 for PI.LocCntLat.GC.dual_mem_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:57.082529+00:00
-- url     : https://prove2.me/submissions/c7815a7c-2274-4510-8052-dcc123712f39

import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Theorems.hex_96.hex_79.Thm_P2M_PI_LocCntLat_GC_h_zero_right__ec45a7bc468b
import Theorems.hex_a1.hex_3e.Thm_P2M_PI_LocCntLat_GC_h_smul_right__061044b9c53c
import Theorems.hex_f4.hex_3d.Thm_PI_LocCntLat_GC_cj_mem_O
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_7c.hex_61.Thm_PI_LocHerm_SlopeTestRemainingChoices_cj_mem_O

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
namespace PI.LocCntLat.GC
open PI.LocCntLat.GE
section Lin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem hermSp_h_add_right (H : HermSp M V) (w x y : V) : H.h w (x + y) = H.h w x + H.h w y := by
  rw [H.h_herm, H.h_add_left, map_add, ← H.h_herm, ← H.h_herm]
end Lin
section Dual
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end Dual
end PI.LocCntLat.GC
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocCntLat.GC
theorem _root_.solution (H : HermSp M V) {r : ℕ} (t : Term V M r) {u : V}
    (hu : u ∈ Submodule.span E (Set.range (H.MMfam t))) (j : Fin (r + 1) ⊕ Fin (r + 1))
    (hu' : ∀ i, H.h u (H.MMfam t i) = if i = j then 1 else 0) : u ∈ MMsharp H t := by
  show u ∈ Submodule.span E (Set.range (H.MMfam t)) ∧ ∀ m ∈ MMo H t, H.h u m ∈ M.L.O
  refine ⟨hu, fun m hm => ?_⟩
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hu' i]
    split_ifs
    · exact M.L.O.one_mem
    · exact M.L.O.zero_mem
  | zero => rw [h_zero_right']; exact M.L.O.zero_mem
  | add x y _ _ hx hy => rw [hermSp_h_add_right]; exact M.L.O.add_mem hx hy
  | smul c x _ hx => rw [Subring.smul_def, h_smul_right']; exact M.L.O.mul_mem (cj_mem_O _ c.2) hx
end PI.LocCntLat.GC
