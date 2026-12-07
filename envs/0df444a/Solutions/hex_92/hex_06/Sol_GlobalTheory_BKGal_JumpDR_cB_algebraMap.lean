-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.cB_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:53.375412+00:00
-- url     : https://prove2.me/submissions/03ed374a-ae8f-4c7e-b80a-b6e2525087b0

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Theorems.hex_49.hex_3b.Thm_GlobalTheory_BKGal_JumpDR_zA_eq_algebraMap_pt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_34.hex_9b.Thm_GeneratorRelation_Bridge_zB_eq_aB_zA
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_RingIface_zB_eq_aB_zA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR
variable {l : ℕ} [Fact l.Prime] {Pl : LocPrime l} {AI : LocAinf l Pl} (Td : LocTied l Pl AI)
namespace GlobalTheory.BKGal.JumpDR
theorem _root_.solution (z : ℤ_[l]) :
    cB Td (algebraMap ℤ_[l] (Per.Bcris l) z) = algebraMap ℚ_[l] Pl.R.BdR (z : ℚ_[l]) := by
  have h : Td.eB.symm (Per.zB l z) = algebraMap ℚ_[l] Pl.R.B (z : ℚ_[l]) := by
    rw [← Td.zB z, RingEquiv.symm_apply_apply]
  have hz : Per.zB l z = algebraMap ℤ_[l] (Per.Bcris l) z :=
    (GlobalTheory.RingIface.zB_eq_aB_zA l z).trans (congrArg (Per.aB l) (zA_eq_algebraMap_pt l z))
  rw [← hz]
  change Pl.ιB (Td.eB.symm (Per.zB l z)) = _
  rw [h, AlgHom.commutes]
end GlobalTheory.BKGal.JumpDR
