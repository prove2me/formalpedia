-- Prove2me | solution 1 for GlobalTheory.NModHigh.conn_mem_uL_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:31.363353+00:00
-- url     : https://prove2.me/submissions/464982a8-a33a-4f8e-9287-12c73c3042ea

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_ca.hex_c3.Thm_GlobalTheory_NModHigh_N_X_pow
import Theorems.hex_cc.hex_db.Thm_GlobalTheory_NModHigh_X_pow_smul_mem_MMHigh
import Theorems.hex_29.hex_27.Thm_GlobalTheory_NModHigh_L_le_MM
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_NModHigh_MM_le_sup
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_NModHigh_conn_mem_MMHigh
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
import Theorems.hex_eb.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ImageStableDegreeBounds_mem_mulL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι)
    (hMM : ∀ m ∈ P.MM, P.conn m ∈ P.MM) (i : ℕ) {x : Vec K a ι} (hx : x ∈ uL P i ⊔ MMHigh P) :
    P.conn x ∈ uL P i ⊔ MMHigh P := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_mulL.1 hy
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (MM_le_sup hR P (hMM y' (L_le_MM P hy')))
  have h1 : P.conn ((X : K⟦X⟧) ^ i • y' + z) =
      (X : K⟦X⟧) ^ i • (i • y' + p) + ((X : K⟦X⟧) ^ i • q + P.conn z) := by
    rw [map_add, P.conn_smul, N_X_pow, ← hpq, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul,
      smul_add, smul_add]
    abel
  rw [h1]
  exact Submodule.add_mem_sup (mem_mulL.2 ⟨_, add_mem (nsmul_mem hy' i) hp, rfl⟩)
    (add_mem (X_pow_smul_mem_MMHigh P i hq) (conn_mem_MMHigh hR P hMM hz))
end GlobalTheory.NModHigh
