-- Prove2me | solution 1 for GlobalTheory.InvariantLift.u_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:49.799534+00:00
-- url     : https://prove2.me/submissions/5da3fd2a-6729-4425-aecf-55b3aa3ffadb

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
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_InvariantLift_iD_apply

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
theorem _root_.solution (J : ThetaL P AI) (w : P.R.BdR) (hw : w ∈ (P.PD (botExt l)).Fil 0)
    (ht : P.ιB P.tB = P.ιB (AI.ιA AI.ξ) * w) (c : ℤ) (x : P.R.BdR) :
    (u : P.R.BdR) * x ∈ (P.PD (botExt l)).Fil (c + 1) ↔ x ∈ (P.PD (botExt l)).Fil c := by
  constructor
  · intro h
    have h1 := (P.PD (botExt l)).Fil_mul _ _ _ _ hw h
    rw [zero_add, J.fil_succ_iff_mul_t] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    have hunit : IsUnit (P.ιB P.tB) := by
      have := (P.PD (botExt l)).t_unit
      rw [P.period_datum_t_eq] at this
      exact this.map P.ιB
    have : x = y := by
      apply hunit.mul_left_cancel
      rw [← hxy, ht, hu, iD_apply]
      ring
    rwa [this]
  · intro h
    have h1 : (u : P.R.BdR) ∈ (P.PD (botExt l)).Fil 1 := by
      rw [hu, iD_apply]
      exact (AI.ainf_image_mem_filtration_one_iff (botExt l) AI.ξ).mpr ⟨1, (mul_one _).symm⟩
    rw [add_comm]
    exact (P.PD (botExt l)).Fil_mul _ _ _ _ h1 h
end GlobalTheory.InvariantLift
