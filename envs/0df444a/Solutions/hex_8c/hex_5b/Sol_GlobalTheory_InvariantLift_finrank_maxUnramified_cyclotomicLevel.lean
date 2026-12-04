-- Prove2me | solution 1 for GlobalTheory.InvariantLift.finrank_maxUnramified_cyclotomicLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:19.873596+00:00
-- url     : https://prove2.me/submissions/119b471c-03ab-4396-b5d3-bcc837f6e35d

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
import Theorems.hex_71.hex_42.Thm_GlobalTheory_Cyc_finrank_Ks_and_chi_surjective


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.InvariantLift
theorem _root_.solution (K : FinExt l) (j : ℕ) (hj : 1 ≤ j) :
    finrank ℚ_[l] ↥(K0 (lev K j)) = finrank ℚ_[l] ↥(K0 K) := by
  have h1 := (GlobalTheory.Cyc.finrank_Ks_and_chi_surjective l K).1 j hj
  have h2 := (GlobalTheory.Cyc.finrank_Ks_and_chi_surjective l (lev K j)).1 j hj
  have h3 : Ks (lev K j) j = Ks K j := by
    apply le_antisymm
    · exact sup_le inf_le_left le_sup_right
    · refine sup_le (le_sup_of_le_left (le_inf ?_ inf_le_right)) le_sup_right
      exact le_sup_left
  rw [h3, h1] at h2
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hpos : 0 < (l - 1) * l ^ (j - 1) := Nat.mul_pos (by omega) (by positivity)
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm
end GlobalTheory.InvariantLift
