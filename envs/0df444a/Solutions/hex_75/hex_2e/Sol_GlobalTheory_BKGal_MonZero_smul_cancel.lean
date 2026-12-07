-- Prove2me | solution 1 for GlobalTheory.BKGal.MonZero.smul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:18.622475+00:00
-- url     : https://prove2.me/submissions/f0b269b0-ee53-4b94-a8c8-39921b26d326

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_2b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryMemCocyclesOddPrimeStatement
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirectStatement
import Definitions.hex_2c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisTensorLatticeEquivPeriodRingStatement
import Definitions.hex_2a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialCocycleMemLPowLatticeStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusPotentialCocycleClassStatement
import Definitions.hex_e0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCoboundaryMemLatticeInvLOfMonodromyEqZeroStatement
import Definitions.hex_e0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleMemLatticeOnKummerTowerGaloisStatement
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisClassOfMonodromyEqZero
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow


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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.MonZero
variable {l : ℕ} [hl : Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O]
  [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K]
namespace GlobalTheory.BKGal.MonZero
theorem _root_.solution (T : LocLat (Gl l) ℚ_[l] K O) (c : ℕ) {u v : TW (OB l O) T}
    (h : ((l : O) ^ c) • u = ((l : O) ^ c) • v) : u = v := by
  have e : ∀ w : TW (OB l O) T, ((l : O) ^ c) • w = ((l : OB l O) ^ c) • w := by
    intro w
    rw [← algebraMap_smul (OB l O) ((l : O) ^ c) w, map_pow, map_natCast]
  rw [e, e] at h
  exact (isUnit_l_OB.pow c).smul_left_cancel.1 h
end GlobalTheory.BKGal.MonZero
