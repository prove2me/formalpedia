-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.algRes_of_logResStC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:47.277055+00:00
-- url     : https://prove2.me/submissions/8fa32de6-5510-4a3b-861e-35c00c789054

import Definitions.hex_b6.hex_69.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsSncDataW
import Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NormEvalLeOfVarsSubset
import Definitions.hex_c9.hex_a1.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WCharts
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Theorems.hex_2f.hex_82.Thm_ReciprocityTheory_AnForm_R_AffPres_ringKrullDim_stalk
import Theorems.hex_c7.hex_ce.Thm_ReciprocityTheory_AnForm_R_WData_ringKrullDim_stalk
import Theorems.hex_8e.hex_19.Thm_ReciprocityTheory_AnForm_R_exists_wData_of_logRes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hQ : FinalTheorems.FinTypeQE)
    (P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)) (e : ℕ)
    (hP : IsMultiHomogIdeal P) (hrad : P.IsRadical) (hD : IsMultiHomogIdeal D)
    (hcomp : ∀ Q ∈ P.minimalPrimes, IsRelevant Q → ¬ D ≤ Q)
    (hsing : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval z h = 0) →
      ¬ IsRegularLocalRing (locAt (chartIdeal P p) z) → ∀ f ∈ D, eval z f = 0)
    (hdim : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval z h = 0) →
      ringKrullDim (locAt (chartIdeal P p) z) = e)
    (hL : FinalTheorems.LogResStC (projX P hP) (projB P D hP)) :
    Nonempty (AlgRes ι P D e) := by
  obtain ⟨w⟩ := exists_wData_of_logRes hQ hP hD hrad hsing hcomp hL
  exact ⟨w.toAlgRes (w.ringKrullDim_stalk e hD hcomp hdim) hD hcomp⟩
end ReciprocityTheory.AnForm.R
