-- Prove2me | solution 1 for DetAuctions.footnote_7_homogeneity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:35:06.890698+00:00
-- url     : https://prove2.me/submissions/58efc167-6cfb-4ad4-be31-6487dc45f0d8

import Mathlib
import Definitions.hex_d1.hex_73.Def_MultiItemRev_Decomp_Model

open MeasureTheory MultiItemRev.Decomp
open scoped NNReal ENNReal

namespace DetAuctionsHomog

/-- The mechanism `x ↦ (q(c·x), c⁻¹·s(c·x))`. -/
noncomputable def rescale {ι : Type*} (c : ℝ≥0) (M : Mechanism ι) : Mechanism ι where
  q := fun x => M.q (c • x)
  s := fun x => (c : ℝ)⁻¹ * M.s (c • x)

lemma rescale_util {ι : Type*} [Fintype ι] (c : ℝ≥0) (hc : 0 < c) (M : Mechanism ι)
    (x x' : ι → ℝ≥0) :
    ∑ i, (rescale c M).q x' i * (x i : ℝ) - (rescale c M).s x' =
      (c : ℝ)⁻¹ * (∑ i, M.q (c • x') i * ((c • x) i : ℝ) - M.s (c • x')) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [rescale, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

lemma rescale_admissible {ι : Type*} [Fintype ι] (c : ℝ≥0) (hc : 0 < c) (M : Mechanism ι)
    (hM : IsAdmissible M) : IsAdmissible (rescale c M) := by
  obtain ⟨hF, hIC, hIR, hs⟩ := hM
  have hci : (0 : ℝ) ≤ (c : ℝ)⁻¹ := inv_nonneg.mpr c.2
  refine ⟨fun x i => hF (c • x) i, fun x x' => ?_, fun x => ?_, ?_⟩
  · unfold buyerPayoff
    rw [rescale_util c hc, rescale_util c hc]
    exact mul_le_mul_of_nonneg_left (hIC (c • x) (c • x')) hci
  · unfold buyerPayoff
    rw [rescale_util c hc]
    exact mul_nonneg hci (hIR (c • x))
  · exact (hs.comp (measurable_const_smul c)).const_mul _

lemma toENNReal_coe_sub (A B : ℝ≥0∞) : ((A : EReal) - (B : EReal)).toENNReal = A - B := by
  rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg B), EReal.toENNReal_coe, EReal.toENNReal_coe]

lemma Rev_map_le {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ≥0)) (c : ℝ≥0) (hc : 0 < c) :
    Rev (μ.map (fun x => c • x)) ≤ (c : ℝ≥0∞) * Rev μ := by
  unfold Rev
  refine iSup₂_le fun M hM => ?_
  have hsm : Measurable (fun x : ι → ℝ≥0 => c • x) := measurable_const_smul c
  have key : ∀ f : ℝ → ℝ, Measurable f → (∀ y, f ((c : ℝ) * y) = (c : ℝ) * f y) →
      ∫⁻ x, ENNReal.ofReal (f (M.s x)) ∂(μ.map (fun x => c • x)) =
        (c : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (f ((rescale c M).s x)) ∂μ := by
    intro f hf hhom
    rw [lintegral_map (f := fun x => ENNReal.ofReal (f (M.s x))) (hf.comp hM.2.2.2).ennreal_ofReal hsm,
      ← lintegral_const_mul (f := fun x => ENNReal.ofReal (f ((rescale c M).s x))) _
      (hf.comp (rescale_admissible c hc M hM).2.2.2).ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have : M.s (c • x) = (c : ℝ) * (rescale c M).s x := by
      simp only [rescale]; field_simp
    simp only [this, hhom]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  have e : (expRevenue (μ.map (fun x => c • x)) M).toENNReal =
      (c : ℝ≥0∞) * (expRevenue μ (rescale c M)).toENNReal := by
    unfold expRevenue
    have h1 := key id measurable_id (fun _ => rfl)
    have h2 := key (fun y => -y) measurable_neg (fun y => by simp [mul_neg])
    simp only [id] at h1 h2
    rw [h1, h2, toENNReal_coe_sub, toENNReal_coe_sub]
    rw [ENNReal.mul_sub (fun _ _ => ENNReal.coe_ne_top)]
  rw [e]
  gcongr
  exact le_iSup₂ (f := fun (M : Mechanism ι) (_ : IsAdmissible M) =>
    (expRevenue μ M).toENNReal) (rescale c M) (rescale_admissible c hc M hM)

end DetAuctionsHomog

open DetAuctionsHomog in
theorem solution {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ≥0))
    [IsProbabilityMeasure μ] (lam : ℝ≥0) (hlam : 0 < lam) :
    Rev (μ.map (fun x => lam • x)) = (lam : ℝ≥0∞) * Rev μ := by
  refine le_antisymm (Rev_map_le μ lam hlam) ?_
  have hsm : ∀ c : ℝ≥0, Measurable (fun x : ι → ℝ≥0 => c • x) := fun c => measurable_const_smul c
  have hback : (μ.map (fun x => lam • x)).map (fun x => lam⁻¹ • x) = μ := by
    have hid : (fun x : ι → ℝ≥0 => lam⁻¹ • x) ∘ (fun x => lam • x) = id := by
      funext x; simp [smul_smul, inv_mul_cancel₀ hlam.ne']
    rw [Measure.map_map (hsm _) (hsm _), hid, Measure.map_id]
  have h := Rev_map_le (μ.map (fun x => lam • x)) lam⁻¹ (inv_pos.mpr hlam)
  rw [hback] at h
  calc (lam : ℝ≥0∞) * Rev μ ≤ (lam : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) * Rev (μ.map (fun x => lam • x))) :=
        by gcongr
    _ = Rev (μ.map (fun x => lam • x)) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hlam.ne', ENNReal.coe_one, one_mul]
