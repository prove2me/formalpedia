-- Prove2me | solution 1 for GlobalTheory.AnValAd.mk_psIn_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:07.384773+00:00
-- url     : https://prove2.me/submissions/23169f67-4e38-4194-8e28-ea63c212167e

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_b4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameAdjointnessSeriesTrivial
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_AnValAd_psJet_CX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnValAd
namespace GlobalTheory.AnValAd
theorem _root_.solution {n' g : ℕ} (m : ℕ) (i : Fin n') (c : ℂ) (j : Fin g) :
    Ideal.Quotient.mk (orig ℂ (Fin n' × Fin g) ^ (m + 1))
      (psIn g m ![i] (MvPowerSeries.C c * MvPowerSeries.X ((0 : Fin 1), j))) =
      Ideal.Quotient.mk _ (MvPolynomial.C c * MvPolynomial.X (i, j)) := by
  have h := psJet_CX m c ((0 : Fin 1), j)
  unfold psJet at h
  have h' := congrArg (⇑(jetMap (fun p : Fin 1 × Fin g =>
      (MvPolynomial.X (![i] p.1, p.2) : MvPolynomial (Fin n' × Fin g) ℂ)) (fun _ => X_mem_orig _) :
      Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin n' × Fin g) m)) h
  have e1 : ∀ P : MvPolynomial (Fin 1 × Fin g) ℂ,
      (jetMap (fun p : Fin 1 × Fin g => (MvPolynomial.X (![i] p.1, p.2) : MvPolynomial (Fin n' × Fin g) ℂ))
        (fun _ => X_mem_orig _) : Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin n' × Fin g) m)
        (Ideal.Quotient.mk (orig ℂ (Fin 1 × Fin g) ^ (m + 1)) P) =
      Ideal.Quotient.mk (orig ℂ (Fin n' × Fin g) ^ (m + 1)) (MvPolynomial.aeval
        (fun p : Fin 1 × Fin g => (MvPolynomial.X (![i] p.1, p.2) : MvPolynomial (Fin n' × Fin g) ℂ)) P) :=
    fun _ => rfl
  rw [e1, e1, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq] at h'
  unfold psIn
  rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename _ _), MvPolynomial.aeval_rename]
  exact h'
end GlobalTheory.AnValAd
