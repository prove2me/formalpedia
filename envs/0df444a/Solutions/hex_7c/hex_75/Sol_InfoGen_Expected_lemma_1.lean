-- Prove2me | solution 1 for InfoGen.Expected.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:13:18.302467+00:00
-- url     : https://prove2.me/submissions/0b7de5dc-ba12-4aa9-a680-cb3f2229a17b

import Mathlib
import Definitions.hex_24.hex_48.Def_InfoGen_Expected_Setting

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open scoped ProbabilityTheory
open LearnStability.Characterization Real
noncomputable section
open InfoGen.Expected Real
namespace KLTransfer

lemma young (x y : ℝ) (hx : 0 ≤ x) :
    |x*y| ≤ |x*log x| + exp (1*y) + exp (-1*y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp
    positivity
  have a (s : ℝ) : x*s ≤ x*log x + exp s := by
    have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-log x)) hx
    rw [exp_sub,exp_log h,div_mul_cancel₀ _ h.ne'] at u
    linarith
  rw [one_mul,neg_one_mul]
  exact abs_le.mpr ⟨by linarith [a (-y),le_abs_self (x*log x),exp_pos y],
    by linarith [a y,le_abs_self (x*log x),exp_pos (-y)]⟩

lemma optimize (d v I : ℝ) (hv : 0 ≤ v) (h : ∀ t : ℝ, t*d ≤ I+v*t^2/2) :
    |d| ≤ √(2*v*I) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases hv.eq_or_lt with e|e
  · by_cases hd : d = 0
    · simp [hd,← e]
    have r := h ((I+1)/d)
    rw [div_mul_cancel₀ _ hd, ← e] at r
    linarith
  have r := h (d/v)
  field_simp at r
  nlinarith

lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF f v Q) (hK : klDiv P Q ≠ ⊤) :
    Integrable f P ∧ |∫ z, f z ∂P| ≤ √(2*(v:ℝ)*(klDiv P Q).toReal) := by
  obtain ⟨ac,hi⟩ := klDiv_ne_top_iff.mp hK
  have fi : Integrable f P := by
    rw [← integrable_toReal_rnDeriv_mul_iff ac] at hi ⊢
    apply ((hi.abs.add (h.integrable_exp_mul 1)).add (h.integrable_exp_mul (-1))).mono'
    · exact (Measure.measurable_rnDeriv P Q).ennreal_toReal.aestronglyMeasurable.mul
        h.integrable.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact young _ _ ENNReal.toReal_nonneg
  refine ⟨fi, optimize _ _ _ v.coe_nonneg ?_⟩
  intro t
  have he := h.integrable_exp_mul t
  let G := Q.tilted (fun z => t * f z)
  let : IsProbabilityMeasure G := isProbabilityMeasure_tilted he
  have ag : P ≪ G := ac.trans (absolutelyContinuous_tilted he)
  have r := integral_llr_tilted_right ac (fi.const_mul t) he hi
  rw [← toReal_klDiv_of_measure_eq ag (by simp),← toReal_klDiv_of_measure_eq ac (by simp),
    integral_const_mul] at r
  have hm := (Real.log_le_iff_le_exp (integral_exp_pos he)).mpr (h.mgf_le t)
  linarith [show 0 ≤ (klDiv P G).toReal from ENNReal.toReal_nonneg]

end KLTransfer
open KLTransfer

theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (f : α × β → ℝ) (σ : ℝ≥0)
    (hsub : HasSubgaussianMGF (fun q => f q - ∫ q', f q' ∂(P.fst.prod P.snd)) (σ ^ 2)
      (P.fst.prod P.snd))
    (hI : mutualInfo P ≠ ⊤) :
    |∫ q, f q ∂P - ∫ q, f q ∂(P.fst.prod P.snd)|
      ≤ Real.sqrt (2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal) := by
  let c := ∫ z, f z ∂(P.fst.prod P.snd)
  obtain ⟨hi,hb⟩ := transfer hsub (show klDiv P (P.fst.prod P.snd) ≠ ⊤ from hI)
  have fi : Integrable f P := by
    refine (hi.add (integrable_const c)).congr (ae_of_all _ fun z => ?_)
    exact sub_add_cancel _ _
  rw [integral_sub fi (integrable_const _),integral_const,probReal_univ,one_smul,NNReal.coe_pow] at hb
  exact hb

end
