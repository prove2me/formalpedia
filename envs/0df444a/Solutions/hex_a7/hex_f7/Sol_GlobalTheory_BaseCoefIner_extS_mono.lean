-- Prove2me | solution 1 for GlobalTheory.BaseCoefIner.extS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:53.687727+00:00
-- url     : https://prove2.me/submissions/e8ed5b28-2440-4765-9569-6d2ca9d259dd

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_49.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclIntegral
import Definitions.hex_b5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapTensorOneCommDiagonalAction
import Definitions.hex_f8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughCharactersLatticeCoefficientExtens
import Theorems.hex_c2.hex_f2.Thm_CJ_extS_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BaseCoef
noncomputable section
open GlobalTheory GlobalTheory.BaseCoefIner
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
namespace GlobalTheory.BaseCoefIner
theorem _root_.solution {S T : Submodule K W} (h : S ≤ T) : CJ.extS L S ≤ CJ.extS L T := by
  have := CJ.extS_inf (L := L) S T
  rw [inf_eq_left.2 h] at this
  rw [this]
  exact inf_le_right
end GlobalTheory.BaseCoefIner
