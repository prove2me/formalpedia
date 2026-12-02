-- Prove2me | solution 1 for GlobalTheory.NModHigh.modHigh_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:56.910163+00:00
-- url     : https://prove2.me/submissions/eac9ccca-b10d-486e-a75f-37c79ec3e680

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_NModHigh_modHigh_of_proj
import Theorems.hex_6f.hex_33.Thm_GlobalTheory_NModHigh_isoProj_mem
import Theorems.hex_fd.hex_17.Thm_GlobalTheory_NModHigh_isoProj_of_mem
import Theorems.hex_75.hex_b2.Thm_GlobalTheory_NModHigh_isoProj_mem_L
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_NModHigh_isoProj_mem_MMHigh
import Theorems.hex_fa.hex_8d.Thm_GlobalTheory_NModHigh_isoProj_mem_uL
import Theorems.hex_c4.hex_8a.Thm_GlobalTheory_NModHigh_conn_mem_isotypic
import Theorems.hex_62.hex_6b.Thm_GlobalTheory_NModHigh_modHigh_top_dat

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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (D : BKDat O K l e a ι η H) (c : ZMod e) :
    ModHigh D.toPhiMod (D.desc.isotypic c) :=
  modHigh_of_proj (isoProj D.desc c) (isoProj_mem D.desc c) (fun _ hv => isoProj_of_mem D.desc c hv)
    (fun _ hv => isoProj_mem_L D.desc c hv) (fun _ hv => isoProj_mem_MMHigh D.desc c hv)
    (fun i _ hv => isoProj_mem_uL D.desc c i hv) (fun _ hv => conn_mem_isotypic D.desc c hv)
    (modHigh_top_dat hR D)
end GlobalTheory.NModHigh
