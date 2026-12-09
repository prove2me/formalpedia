-- Prove2me | solution 1 for AgnGaussTomo.Supplement.spectral_gap_discrimination
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T02:03:30.025168+00:00
-- url     : https://prove2.me/submissions/b873652e-204a-4408-b61e-dfc6758f9884

import Mathlib
import Definitions.hex_91.hex_d0.Def_AgnGaussTomo_infid
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open QAlgorithms.Papers.Independent.Dependency50.P33 (State PureState rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory MarkovChainCLT
open scoped ENNReal

namespace AgnGaussTomo.Supplement
noncomputable section

private lemma pure_expectation {n : ℕ} (ρ : State (Occupation (Fin n)))
    (T : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
    (hT : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρ.coefficients i j * v j) ((T v) i))
    (v : Hilbert (Occupation (Fin n))) :
    infid ρ.coefficients (rankOne v) = 1 - (inner ℂ v (T v)).re := by
  rw [infid, lp.inner_eq_tsum]
  congr 2
  apply tsum_congr
  intro i
  calc _ = ∑' j, (ρ.coefficients i j * v j) * star (v i) := by
         apply tsum_congr; intro j; simp only [rankOne]; ring
       _ = (T v) i * star (v i) := ((hT v i).mul_right (star (v i))).tsum_eq
       _ = _ := rfl

/-- A spectral gap for the average input forces distinguishable output laws,
even for an arbitrary pure-state estimator without a measurability assumption.
The two tolerances can differ. -/
private theorem discrimination {n : ℕ} (ρp ρm : State (Occupation (Fin n)))
    (Tp Tm : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
    (hTp : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρp.coefficients i j * v j) ((Tp v) i))
    (hTm : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρm.coefficients i j * v j) ((Tm v) i))
    {O : Type*} [MeasurableSpace O] (est : O → PureState (Occupation (Fin n)))
    (P Q : Measure O) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : ℝ) (hgap : ‖Tp + Tm‖ < 2-a-b)
    (hp : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρp.coefficients (est x).1.coefficients ≤ a) ∧
      ENNReal.ofReal (2/3) ≤ P B)
    (hm : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρm.coefficients (est x).1.coefficients ≤ b) ∧
      ENNReal.ofReal (2/3) ≤ Q B) : 1/3 ≤ tvDist P Q := by
  obtain ⟨A,mA,hA,pA⟩ := hp
  obtain ⟨B,mB,hB,qB⟩ := hm
  have hdis : A ⊆ Bᶜ := by
    intro x hx hxb
    obtain ⟨v,hv,he⟩ := (est x).2
    have hpure := hA x hx
    have hmure := hB x hxb
    rw [he,pure_expectation ρp Tp hTp] at hpure
    rw [he,pure_expectation ρm Tm hTm] at hmure
    let T := Tp + Tm
    have h : (inner ℂ v (T v)).re ≤ ‖T‖ := calc
      _ ≤ ‖inner ℂ v (T v)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
      _ = _ := by simp [hv]
    simp only [T,add_apply,inner_add_right,Complex.add_re] at h
    linarith
  have hPA : 2/3 ≤ P.real A := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2/3)] using ENNReal.toReal_mono (measure_ne_top P A) pA
  have hQB : 2/3 ≤ Q.real B := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2/3)] using ENNReal.toReal_mono (measure_ne_top Q B) qB
  have hQA : Q.real A ≤ 1-Q.real B := by
    simpa [measureReal_compl mB] using measureReal_mono (μ := Q) hdis
  unfold tvDist
  calc (1/3 : ℝ) ≤ |P.real A - Q.real A| := (by linarith : (1/3:ℝ) ≤ P.real A - Q.real A).trans (le_abs_self _)
       _ ≤ _ := by
         refine le_csSup ?_ ⟨A,mA,rfl⟩
         refine ⟨1,?_⟩
         rintro _ ⟨D,_,rfl⟩
         change |P.real D - Q.real D| ≤ 1
         rw [abs_le]
         constructor <;> linarith [measureReal_nonneg (μ:=P) (s:=D), measureReal_nonneg (μ:=Q) (s:=D),
           show P.real D ≤ 1 from measureReal_le_one, show Q.real D ≤ 1 from measureReal_le_one]

end
end AgnGaussTomo.Supplement

open AgnGaussTomo in
theorem solution {n : ℕ} (ρp ρm : State (Occupation (Fin n)))
    (Tp Tm : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
    (hTp : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρp.coefficients i j * v j) ((Tp v) i))
    (hTm : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρm.coefficients i j * v j) ((Tm v) i))
    {O : Type*} [MeasurableSpace O] (est : O → PureState (Occupation (Fin n)))
    (P Q : Measure O) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : ℝ) (hgap : ‖Tp + Tm‖ < 2-a-b)
    (hp : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρp.coefficients (est x).1.coefficients ≤ a) ∧
      ENNReal.ofReal (2/3) ≤ P B)
    (hm : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρm.coefficients (est x).1.coefficients ≤ b) ∧
      ENNReal.ofReal (2/3) ≤ Q B) : 1/3 ≤ tvDist P Q := AgnGaussTomo.Supplement.discrimination ρp ρm Tp Tm hTp hTm est P Q a b hgap hp hm
