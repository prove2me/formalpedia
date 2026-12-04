-- Prove2me | solution 1 for GlobalTheory.InvariantLift.beta_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:35.107211+00:00
-- url     : https://prove2.me/submissions/78bd232a-6275-48fc-8aeb-c0ec56cbd085

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_23.hex_78.Thm_GlobalTheory_InvariantLift_iD_act
import Theorems.hex_c4.hex_3e.Thm_GlobalTheory_InvariantLift_beta_clear
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
variable (u : (P.R.BdR)ˣ)
variable (hu : (u : P.R.BdR) = iD AI AI.ξ)
include hu
namespace GlobalTheory.InvariantLift
theorem _root_.solution (a : ℤ) (g : GQ l) (m m' : ↥(Mxi (AinfSub l) (xiU AI) a))
    (h : (m' : WCb l) = AI.actWCbHom g m) : beta AI u a m' = P.actQdR g (beta AI u a m) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 ≤ a + N := ⟨a.natAbs, by omega⟩
  obtain ⟨y0, h0, h0'⟩ := beta_clear AI u hu a N hN m
  obtain ⟨y1, h1, h1'⟩ := beta_clear AI u hu a N hN m'
  obtain ⟨b, hb⟩ := xi_dvd_act AI g AI.ξ ⟨1, (mul_one _).symm⟩
  have h2 := congrArg (AI.actWCbHom g) h0
  rw [map_mul, map_pow, inclW_act, inclW_act, hb, ← h, map_mul, mul_pow, mul_right_comm, h1,
    ← map_pow, ← map_mul] at h2
  have h3 := congrArg (iD AI) (inclW_inj h2)
  rw [iD_act, ← h0', map_mul, ← h1', map_mul, map_pow, map_pow] at h3
  have h4 : P.actQdR g u = u * iD AI b := by rw [hu, ← iD_act, hb, map_mul]
  have h5 : IsUnit (P.actQdR g u ^ N) := ((Units.isUnit u).map (P.actQdR g)).pow N
  apply h5.mul_left_cancel
  rw [← h3, h4]
  ring
end GlobalTheory.InvariantLift
