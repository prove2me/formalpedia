-- Prove2me | solution 1 for GlobalTheory.NModHigh.modHigh_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:05:57.565157+00:00
-- url     : https://prove2.me/submissions/da417a94-df15-49d3-961f-c8cac96d5429

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_be.hex_ac.Thm_GlobalTheory_NModHigh_part_top
import Theorems.hex_82.hex_2e.Thm_GlobalTheory_NModHigh_MM_eq_sup
import Theorems.hex_82.hex_7d.Thm_GlobalTheory_NModHigh_inter_eq_vL
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_NModHigh_conn_mem_MMHigh
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_NModHigh_conn_mem_uL_sup
import Theorems.hex_03.hex_c9.Thm_GlobalTheory_NModHigh_conn_graded_top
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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι)
    (hX : ∀ m ∈ P.MM, ∃ w ∈ P.MM, P.conn m = (X : K⟦X⟧) • w) : ModHigh P ⊤ := by
  have hMM : ∀ m ∈ P.MM, P.conn m ∈ P.MM := fun m hm => by
    obtain ⟨w, hw, h⟩ := hX m hm
    rw [h]
    exact P.MM.smul_mem (uIn (S O K e)) hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [part_top]
  · exact MM_eq_sup hR P
  · exact inter_eq_vL hR P
  · exact fun x hx => hMM x hx
  · exact fun x hx => conn_mem_MMHigh hR P hMM hx
  · exact fun i x hx => conn_mem_uL_sup hR P hMM i hx
  · exact fun i _ x hx => conn_graded_top hR P hX i hx
end GlobalTheory.NModHigh
