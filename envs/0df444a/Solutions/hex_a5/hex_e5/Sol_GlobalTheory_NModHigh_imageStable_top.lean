-- Prove2me | solution 1 for GlobalTheory.NModHigh.imageStable_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:35.497585+00:00
-- url     : https://prove2.me/submissions/9b1cb63f-6c2a-4d78-a094-e384b51079a2

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_be.hex_ac.Thm_GlobalTheory_NModHigh_part_top
import Theorems.hex_29.hex_27.Thm_GlobalTheory_NModHigh_L_le_MM
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_NModHigh_MM_le_sup
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_NModHigh_conn_mem_MMHigh
import Theorems.hex_c4.hex_4b.Thm_GlobalTheory_NModHigh_app_mem_MMHigh
import Theorems.hex_8e.hex_79.Thm_GlobalTheory_NModHigh_mem_imL
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_BK_Hom_app_conn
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
theorem _root_.solution (hR : RingModHigh O K l e) {P : PhiMod O K l e a ι}
    {Q : PhiMod O K l e a κ} (F : Hom P Q) (hMM₁ : ∀ m ∈ P.MM, P.conn m ∈ P.MM)
    (hMM₂ : ∀ m ∈ Q.MM, Q.conn m ∈ Q.MM) : ImageStable F ⊤ := by
  intro x hx
  simp only [part_top] at hx ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y', hy', hyy⟩ := Submodule.mem_map.1 ((Submodule.restrictScalars_mem O _ _).1 hy)
  simp only [LinearMap.coe_restrictScalars] at hyy
  subst hyy
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (MM_le_sup hR P (hMM₁ y' (L_le_MM P hy')))
  have h1 : Q.conn (F.app y' + z) = F.app p + (F.app q + Q.conn z) := by
    rw [map_add, ← F.app_conn, ← hpq, map_add, add_assoc]
  rw [h1]
  exact Submodule.add_mem_sup (mem_imL F hp)
    (add_mem (app_mem_MMHigh F hq) (conn_mem_MMHigh hR Q hMM₂ hz))
end GlobalTheory.NModHigh
