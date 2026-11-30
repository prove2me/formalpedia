-- Prove2me | solution 1 for PI.OrbJet.OJ.applyTerm_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:12.618008+00:00
-- url     : https://prove2.me/submissions/b96ecb27-6501-42be-a239-f42254e9f022

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Theorems.hex_58.hex_e6.Thm_PI_OrbJet_OJ_split_embDomain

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
    (μ : XZ Lt N0 N1 →₀ ℕ) (c : ℤ) :
    applyTerm l (MvPowerSeries.rename (pEmb φ (Fin N0 × Fin N1)) T) (Finsupp.embDomain (xzEmb φ) μ) c =
      MvPolynomial.rename (pEmb φ (ℕ × Fin N0)) (applyTerm l T μ c) := by
  unfold applyTerm
  rw [split_embDomain, MvPolynomial.rename_monomial, ← Finsupp.embDomain_eq_mapDomain]
  congr 2
  · rw [Finsupp.prod_embDomain]
  · exact MvPowerSeries.coeff_embDomain_rename _ _ _
end PI.OrbJet.OJ
