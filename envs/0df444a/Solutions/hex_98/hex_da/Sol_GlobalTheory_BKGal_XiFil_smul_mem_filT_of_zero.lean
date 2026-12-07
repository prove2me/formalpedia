-- Prove2me | solution 1 for GlobalTheory.BKGal.XiFil.smul_mem_filT_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:57.784582+00:00
-- url     : https://prove2.me/submissions/93900d95-97dc-425b-a8b1-9309460c7564

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulMemFilTOfZero
import Theorems.hex_4c.hex_56.Thm_GlobalTheory_BKGal_XiFil_mul_mem_FilD_of_zero
import Theorems.hex_01.hex_94.Thm_GlobalTheory_BKGal_XiFil_smul_mem_filT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.BKReal GlobalTheory.BKGal
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.XiFil
variable {l : ℕ} [Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O} {K : Type} [NormedField K] [NormedAlgebra ℚ_[l] K] [Algebra O K]
  {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.BKGal.XiFil
theorem _root_.solution {C : GlobalTheory.MemLoc.Core l} {T : LocLat G ℚ_[l] K O} {n : ℤ} {r : OB l O}
    (hr : r ∈ filO O C 0) {v : TW (OB l O) T} (hv : v ∈ filT C T n) : r • v ∈ filT C T n :=
  smul_mem_filT (fun β β' h h' => by rw [map_mul]; exact mul_mem_FilD_of_zero h h') hr hv
end GlobalTheory.BKGal.XiFil
