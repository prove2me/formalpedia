-- Prove2me | solution 1 for GlobalTheory.NModHigh.imageStable_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:32.28405+00:00
-- url     : https://prove2.me/submissions/02fe95fb-af9f-4ac0-8e21-d3042e72f3ab

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_be.hex_ac.Thm_GlobalTheory_NModHigh_part_top
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_NModHigh_mem_part_sup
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
variable [Fact l.Prime]
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q)
    {W : Submodule K (Vec K a κ)} (π : Vec K a κ →ₗ[K] Vec K a κ) (hπW : ∀ v, π v ∈ W)
    (hπ : ∀ v ∈ W, π v = v) (hI : ∀ v ∈ F.imL.restrictScalars O, π v ∈ F.imL.restrictScalars O)
    (hH : ∀ v ∈ MMHigh Q, π v ∈ MMHigh Q) (hW : ∀ v ∈ W, Q.conn v ∈ W) (h : ImageStable F ⊤) :
    ImageStable F W := by
  intro x hx
  have hxW : x ∈ W := (sup_le inf_le_right inf_le_right : part W (F.imL.restrictScalars O) ⊔
    part W (MMHigh Q) ≤ W.restrictScalars O) hx
  have hx' := (sup_le_sup inf_le_left inf_le_left : part W (F.imL.restrictScalars O) ⊔
    part W (MMHigh Q) ≤ F.imL.restrictScalars O ⊔ MMHigh Q) hx
  have h1 := h x (by simpa only [part_top] using hx')
  simp only [part_top] at h1
  exact mem_part_sup π hπW hπ hI hH h1 (hW x hxW)
end GlobalTheory.NModHigh
