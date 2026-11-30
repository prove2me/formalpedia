-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.U_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:28:44.654204+00:00
-- url     : https://prove2.me/submissions/323cd0e9-96b4-4e63-aa10-55282b704015

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
import Theorems.hex_6c.hex_1e.Thm_UpperTheory_Esk_RadialIntegralLemmas_U_int
import Theorems.hex_6a.hex_cf.Thm_UpperTheory_Esk_RadialIntegralLemmas_eta_sq
import Theorems.hex_07.hex_5d.Thm_UpperTheory_Esk_RadialIntegralLemmas_cayley_val
import Theorems.hex_d7.hex_65.Thm_UpperTheory_Esk_RadialIntegralLemmas_rad_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (h1 : B1a) (h2 : B1b) (h3 : B1c) (h22 : B2) (h6 : B6) (k : ℕ) (hk : 4 ≤ k)
    (m : GL (Fin 2) ℝ) (a b : ℝ)
    (h00 : m 0 0 = a) (h01 : m 0 1 = b) (h10 : m 1 0 = -b) (h11 : m 1 1 = a) (hb : b ≠ 0) :
    Integrable (U k m) ∧ ∫ z, U k m z = eta a b ^ k / (1 - eta a b ^ 2) := by
  have hI := U_int h1 h2 h3 h6 k hk m a b h00 h01 h10 h11 hb
  refine ⟨hI, ?_⟩
  have hv : ∀ z : P, z.1.im < 0 → U k m z = 0 := fun z hz => if_neg (not_lt.2 hz.le)
  rw [(h22 (U k m) hv hI).2]
  have hs : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have e := setIntegral_congr_fun hs (μ := volume) (f := fun p : ℝ × ℝ => ((4 * p.1 / (1 - p.1 ^ 2) ^ 2 : ℝ) : ℂ) *
      ext1 (U k m) (Complex.I * (1 + circleMap 0 p.1 p.2) / (1 - circleMap 0 p.1 p.2)))
    (g := fun p : ℝ × ℝ => ((4 * p.1 / (1 - p.1 ^ 2) ^ 2 : ℝ) : ℂ) * (((k : ℂ) - 1) / (4 * Real.pi) *
      (eta a b * (1 - (p.1 : ℂ) ^ 2) / (1 - eta a b ^ 2 * (p.1 : ℂ) ^ 2)) ^ k))
    (fun p hp => by
      simp only []
      rw [cayley_val k m a b h00 h01 h10 h11 hb p.1 p.2 hp.1.1 hp.1.2])
  rw [e, rad_int k (by omega) _ _ _ (eta_sq a b hb).1 (eta_sq a b hb).2]
  have hk1 : ((k : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1z : 1 - eta a b ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm (eta_sq a b hb).2)
  field_simp
end UpperTheory.Esk.RadialIntegralLemmas
