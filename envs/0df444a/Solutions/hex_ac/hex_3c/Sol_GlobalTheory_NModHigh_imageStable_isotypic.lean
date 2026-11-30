-- Prove2me | solution 1 for GlobalTheory.NModHigh.imageStable_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:58:13.380851+00:00
-- url     : https://prove2.me/submissions/7564d25f-aa95-4ce6-b4f7-f6cabd4255c0

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_8e.hex_79.Thm_GlobalTheory_NModHigh_mem_imL
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_NModHigh_imageStable_of_proj
import Theorems.hex_6f.hex_33.Thm_GlobalTheory_NModHigh_isoProj_mem
import Theorems.hex_fd.hex_17.Thm_GlobalTheory_NModHigh_isoProj_of_mem
import Theorems.hex_75.hex_b2.Thm_GlobalTheory_NModHigh_isoProj_mem_L
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_NModHigh_isoProj_mem_MMHigh
import Theorems.hex_73.hex_8c.Thm_GlobalTheory_NModHigh_isoProj_app
import Theorems.hex_c4.hex_8a.Thm_GlobalTheory_NModHigh_conn_mem_isotypic
import Theorems.hex_83.hex_9e.Thm_GlobalTheory_NModHigh_imageStable_top_hom
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) {B₁ : BKDat O K l e a ι η H}
    {B₂ : BKDat O K l e a κ η H} (F : BKHom B₁ B₂) (c : ZMod e) :
    ImageStable F.toHom (B₂.desc.isotypic c) := by
  refine imageStable_of_proj F.toHom (isoProj B₂.desc c) (isoProj_mem _ c)
    (fun _ hv => isoProj_of_mem _ c hv) (fun v hv => ?_) (fun _ hv => isoProj_mem_MMHigh _ c hv)
    (fun _ hv => conn_mem_isotypic _ c hv) (imageStable_top_hom hR F)
  obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.1 ((Submodule.restrictScalars_mem O _ _).1 hv)
  simp only [LinearMap.coe_restrictScalars] at hyv
  subst hyv
  rw [isoProj_app F c y]
  exact mem_imL F.toHom (isoProj_mem_L B₁.desc c hy)
end GlobalTheory.NModHigh
