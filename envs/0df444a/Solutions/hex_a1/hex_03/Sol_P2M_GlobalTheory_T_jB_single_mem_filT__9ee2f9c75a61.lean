-- Prove2me | solution 1 for P2M_GlobalTheory_T_jB_single_mem_filT__9ee2f9c75a61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:42.17007+00:00
-- url     : https://prove2.me/submissions/f0fe714b-990b-413a-a655-b89b95df5049

import Mathlib
import Definitions.hex_3f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JBSingleMemFilT
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulMemFilTOfZero
import Definitions.hex_48.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JBSingleMemFilTStatement
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_BKGal_XiPole_jB_single_mem_filT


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι : Type) [Fintype ι] [DecidableEq ι] (η H : ℕ) (D : BKDat O K l e a ι η H) (T : LocLat (Gl l) ℚ_[l] K O) (R : GalDat t ϖ (sQ l) D T) (C : GlobalTheory.MemLoc.Core l) (i : ι), R.jB (Pi.single i 1) ∈ filT C T (-(η : ℤ)) := by
  first | exact @GlobalTheory.BKGal.XiPole.jB_single_mem_filT | exact GlobalTheory.BKGal.XiPole.jB_single_mem_filT | (intros; apply GlobalTheory.BKGal.XiPole.jB_single_mem_filT <;> assumption)
end _root_.GlobalTheory.T
