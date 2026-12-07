-- Prove2me | solution 1 for GlobalTheory.BKGal.ExtClass.xi_red_of_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:36.826417+00:00
-- url     : https://prove2.me/submissions/6118559e-53e2-445e-9cff-e0d2eecb727e

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_06.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionLatticeIsCrysTameTypeWithJumpsStatement
import Definitions.hex_3b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleTameDescentGoodLatticeStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHomLiftsBreuilKisinDescentHomStatement
import Definitions.hex_ec.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLatticesStatement
import Definitions.hex_53.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePowStatement
import Definitions.hex_85.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentUnitLatticeDatumStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExactTripleJumpsCharactersLiftStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfPhiModuleExactTripleStatement
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPreimageInvertedPrimeBreuilOfExactTripleStatement
import Definitions.hex_9d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionClassEqLPowSmulGaloisStatement
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineClassFromMonodromyKernelElement
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_7e.hex_ee.Thm_GlobalTheory_BK_PhiMod_phi_xi
import Theorems.hex_75.hex_e0.Thm_GlobalTheory_BK_PhiMod_raises_phi
import Theorems.hex_9c.hex_48.Thm_GlobalTheory_BK_PhiMod_red_phi
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_BK_Raises_eq_zero
import Theorems.hex_a2.hex_fc.Thm_GlobalTheory_BK_mem_uPow_one
import Theorems.hex_44.hex_d3.Thm_GlobalTheory_MemLoc_PhiImage_phi_xi
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.ExtClass
namespace GlobalTheory.BKGal.ExtClass
theorem _root_.solution {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : PhiMod O K l e a ι) {u : Vec K a ι} (hu : P.phi u = u) : P.xi (red u) = u := by
  have := P.raises_phi.eq_zero (α := Unit) (σ := id) Function.surjective_id
    (δ := fun _ => u - P.xi (red u)) (fun _ => by rw [mem_uPow_one, map_sub, PhiMod.red_xi, sub_self])
    (fun _ => by rw [map_sub, hu, PhiMod.phi_xi, ← PhiMod.red_phi, hu]) ()
  exact (sub_eq_zero.1 this).symm
end GlobalTheory.BKGal.ExtClass
