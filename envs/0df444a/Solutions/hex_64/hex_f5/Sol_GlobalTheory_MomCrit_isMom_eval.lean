-- Prove2me | solution 1 for GlobalTheory.MomCrit.isMom_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:57.097613+00:00
-- url     : https://prove2.me/submissions/3cb5a9db-4fe4-4059-bdb5-30edcf98788f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_96.hex_41.Thm_GlobalTheory_MomCrit_evalFn_add
import Theorems.hex_d8.hex_9c.Thm_GlobalTheory_MomCrit_evalFn_smul
import Theorems.hex_21.hex_11.Thm_GlobalTheory_MomCrit_evalFn_monomial
import Theorems.hex_28.hex_44.Thm_GlobalTheory_MomCrit_jetL_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {κ : Type} [Fintype κ] {v : κ → V} {G : V → ℂ}
    {μ : C(κ → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q]} (h : IsMom ι v G μ) (P : MvPolynomial κ ℂ) :
    ι (jetL v G P) = μ (evalFn ι P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    have e : MvPolynomial.monomial u c = c • MvPolynomial.monomial u (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, jetL_monomial, smul_eq_mul, map_mul, evalFn_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
    congr 1
    exact h _ (fun l => u.toMultiset.toList.get l) _
      (evalFn_monomial ι u _ (by rw [List.ofFn_get, Multiset.coe_toList]))
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, evalFn_add, map_add]
end GlobalTheory.MomCrit
