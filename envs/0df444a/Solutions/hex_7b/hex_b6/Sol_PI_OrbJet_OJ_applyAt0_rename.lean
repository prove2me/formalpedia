-- Prove2me | solution 1 for PI.OrbJet.OJ.applyAt0_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:01.246137+00:00
-- url     : https://prove2.me/submissions/e555e59c-98b7-49a8-9547-4c05ecdd5516

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Theorems.hex_81.hex_fc.Thm_PI_OrbJet_OJ_applyTerm_rename
import Theorems.hex_37.hex_54.Thm_PI_OrbJet_OJ_applyAt0_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}
variable [Fintype Lt] [DecidableEq Lt] [Fintype Lt'] [DecidableEq Lt'] (l : ℕ) [Fact l.Prime]
namespace PI.OrbJet.OJ
theorem _root_.solution (φ : Lt ↪ Lt') (T : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) :
    applyAt0 N0 N1 l (MvPowerSeries.rename (pEmb φ (Fin N0 × Fin N1)) T) (MvPolynomial.rename (xzMap φ) P) =
      MvPolynomial.rename (pEmb φ (ℕ × Fin N0)) (applyAt0 N0 N1 l T P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [MvPolynomial.rename_monomial, applyAt0_monomial, applyAt0_monomial,
      show Finsupp.mapDomain (xzMap φ) μ = Finsupp.embDomain (xzEmb φ) μ from
        (Finsupp.embDomain_eq_mapDomain (xzEmb φ) μ).symm]
    exact applyTerm_rename l φ T μ c
  | add P Q hP hQ => rw [map_add, applyAt0_add, applyAt0_add, hP, hQ, map_add]
end PI.OrbJet.OJ
