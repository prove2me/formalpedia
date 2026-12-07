-- Prove2me | solution 1 for GlobalTheory.BKGal.XiFil.iB_mem_filO_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:39:10.011253+00:00
-- url     : https://prove2.me/submissions/45d6d254-3381-43af-9466-246f4118fc8d

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulMemFilTOfZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantLatticeFiltrationZero
import Theorems.hex_e1.hex_30.Thm_GlobalTheory_BKGal_XiFil_ImageFil_mul_mem_filO_zero
import Theorems.hex_7e.hex_f7.Thm_GlobalTheory_BKGal_XiFil_ImageFil_toOB_mem_filO
import Theorems.hex_98.hex_6a.Thm_GlobalTheory_BKGal_XiFil_ImageFil_iSl_mem_filO
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix GlobalTheory.BKGal.XiFil
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.XiFil
open GlobalTheory.BKGal.XiFil.ImageFil
namespace GlobalTheory.BKGal.XiFil
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
    (C : GlobalTheory.MemLoc.Core l) (f : ZMod a → invL l (S O K e)), ϖ.iB t K f ∈ filO O C 0 := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ t ϖ C f
  rw [PiSys.iB, glue_apply]
  refine Submodule.sum_mem _ fun τ _ => mul_mem_filO_zero C ?_ (iSl_mem_filO K ϖ C (f τ))
  rw [idem, constB, AlgHom.comp_apply]
  exact toOB_mem_filO C _
end GlobalTheory.BKGal.XiFil
