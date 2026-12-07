-- Prove2me | solution 1 for FisherInfoIneq.mmse_split
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:22:00.922469+00:00
-- url     : https://prove2.me/submissions/c3f36533-f6f2-4c2a-8c25-fc0f1a182de6

import Mathlib
import Definitions.hex_9c.hex_75.Def_FisherInfoIneq_mmse

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open FisherInfoIneq

namespace FisherInfoIneqM4

noncomputable def varENN (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((w - ∫ w', w' ∂ν) ^ 2) ∂ν

lemma lintegral_sq_sub_mean_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    varENN ν ≤ ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν := by
  unfold varENN
  by_cases htop : ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν = ⊤
  · rw [htop]; exact le_top
  have hfin : ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν < ⊤ := lt_top_iff_ne_top.mpr htop
  have hsq_int : Integrable (fun w => (w - c) ^ 2) ν := by
    refine ⟨((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hfin
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  have hsub_int : Integrable (fun w => w - c) ν := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
      (measurable_id.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    change ‖w - c‖ ≤ 1 + (w - c) ^ 2
    rw [Real.norm_eq_abs]
    have h1 : 0 ≤ (|w - c| - 1) ^ 2 := sq_nonneg _
    have h2 : |w - c| ^ 2 = (w - c) ^ 2 := sq_abs _
    nlinarith
  have hw_int : Integrable (fun w : ℝ => w) ν :=
    (hsub_int.add (integrable_const c)).congr (Filter.Eventually.of_forall fun w => by simp)
  set m : ℝ := ∫ w', w' ∂ν
  have hmc_sq_int : Integrable (fun w => (w - m) ^ 2) ν := by
    have hrew : (fun w => (w - m) ^ 2) =
        fun w => (w - c) ^ 2 + (2 * (c - m)) * (w - c) + (c - m) ^ 2 := by
      ext w; ring
    rw [hrew]
    exact (hsq_int.add (hsub_int.const_mul _)).add (integrable_const _)
  have hzero : ∫ w, (w - m) ∂ν = 0 := by
    rw [integral_sub hw_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hexpand : ∫ w, (w - c) ^ 2 ∂ν = (∫ w, (w - m) ^ 2 ∂ν) + (m - c) ^ 2 := by
    have hrew : (fun w => (w - c) ^ 2) =
        fun w => ((w - m) ^ 2 + (2 * (m - c)) * (w - m)) + (m - c) ^ 2 := by
      ext w; ring
    have hlin : Integrable (fun w => 2 * (m - c) * (w - m)) ν :=
      (hw_int.sub (integrable_const m)).const_mul _
    have hsum1 : Integrable (fun w => (w - m) ^ 2 + 2 * (m - c) * (w - m)) ν :=
      hmc_sq_int.add hlin
    rw [hrew, integral_add hsum1 (integrable_const _),
      integral_add hmc_sq_int hlin,
      integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hle : ∫ w, (w - m) ^ 2 ∂ν ≤ ∫ w, (w - c) ^ 2 ∂ν := by
    rw [hexpand]
    linarith [sq_nonneg (m - c)]
  rw [← ofReal_integral_eq_lintegral_ofReal hmc_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

lemma integrable_of_varENN_lt_top {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : varENN ν < ⊤) :
    Integrable (fun w : ℝ => w) ν ∧ Integrable (fun w : ℝ => (w - ∫ w', w' ∂ν) ^ 2) ν := by
  set m : ℝ := ∫ w', w' ∂ν
  have hsq : Integrable (fun w => (w - m) ^ 2) ν := by
    refine ⟨((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) h
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  have hsub : Integrable (fun w => w - m) ν := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono'
      (measurable_id.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    change ‖w - m‖ ≤ 1 + (w - m) ^ 2
    rw [Real.norm_eq_abs]
    have h1 : 0 ≤ (|w - m| - 1) ^ 2 := sq_nonneg _
    have h2 : |w - m| ^ 2 = (w - m) ^ 2 := sq_abs _
    nlinarith
  have hw : Integrable (fun w : ℝ => w) ν :=
    (hsub.add (integrable_const m)).congr (Filter.Eventually.of_forall fun w => by simp)
  exact ⟨hw, hsq⟩

lemma varENN_conv (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    varENN ((ν₁.prod ν₂).map (fun p : ℝ × ℝ => p.1 + p.2)) = varENN ν₁ + varENN ν₂ := by
  set ν₁₂ := (ν₁.prod ν₂).map (fun p : ℝ × ℝ => p.1 + p.2)
  have hm_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  by_cases h1 : varENN ν₁ = ⊤
  · rw [h1, top_add]
    by_contra hne
    have hlt : varENN ν₁₂ < ⊤ := lt_top_iff_ne_top.mpr hne
    set c : ℝ := ∫ z, z ∂ν₁₂
    have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal ((z - c) ^ 2)) :=
      ((measurable_id.sub measurable_const).pow_const 2).ennreal_ofReal
    have heq : varENN ν₁₂ = ∫⁻ n₂, ∫⁻ n₁, ENNReal.ofReal ((n₁ - (c - n₂)) ^ 2) ∂ν₁ ∂ν₂ := by
      unfold varENN
      rw [lintegral_map hmeas hm_add,
        lintegral_prod_symm _ (by fun_prop)]
      congr 1; ext n₂; congr 1; ext n₁
      congr 1; ring
    have hge : ⊤ ≤ varENN ν₁₂ := by
      rw [heq]
      calc (⊤ : ℝ≥0∞)
        _ = ∫⁻ _ : ℝ, (⊤ : ℝ≥0∞) ∂ν₂ := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ n₂, ∫⁻ n₁, ENNReal.ofReal ((n₁ - (c - n₂)) ^ 2) ∂ν₁ ∂ν₂ :=
            lintegral_mono fun n₂ => by rw [← h1]; exact lintegral_sq_sub_mean_le ν₁ (c - n₂)
    exact not_lt_of_ge hge hlt
  by_cases h2 : varENN ν₂ = ⊤
  · rw [h2, add_top]
    by_contra hne
    have hlt : varENN ν₁₂ < ⊤ := lt_top_iff_ne_top.mpr hne
    set c : ℝ := ∫ z, z ∂ν₁₂
    have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal ((z - c) ^ 2)) :=
      ((measurable_id.sub measurable_const).pow_const 2).ennreal_ofReal
    have heq : varENN ν₁₂ = ∫⁻ n₁, ∫⁻ n₂, ENNReal.ofReal ((n₂ - (c - n₁)) ^ 2) ∂ν₂ ∂ν₁ := by
      unfold varENN
      rw [lintegral_map hmeas hm_add,
        lintegral_prod _ (by fun_prop)]
      congr 1; ext n₁; congr 1; ext n₂
      congr 1; ring
    have hge : ⊤ ≤ varENN ν₁₂ := by
      rw [heq]
      calc (⊤ : ℝ≥0∞)
        _ = ∫⁻ _ : ℝ, (⊤ : ℝ≥0∞) ∂ν₁ := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ n₁, ∫⁻ n₂, ENNReal.ofReal ((n₂ - (c - n₁)) ^ 2) ∂ν₂ ∂ν₁ :=
            lintegral_mono fun n₁ => by rw [← h2]; exact lintegral_sq_sub_mean_le ν₂ (c - n₁)
    exact not_lt_of_ge hge hlt
  -- Both varENN ν₁ and varENN ν₂ are finite
  obtain ⟨hw₁, hsq₁⟩ := integrable_of_varENN_lt_top (lt_top_iff_ne_top.mpr h1)
  obtain ⟨hw₂, hsq₂⟩ := integrable_of_varENN_lt_top (lt_top_iff_ne_top.mpr h2)
  set m₁ : ℝ := ∫ w, w ∂ν₁
  set m₂ : ℝ := ∫ w, w ∂ν₂
  have hmean : ∫ z, z ∂ν₁₂ = m₁ + m₂ := by
    rw [show (∫ z, z ∂ν₁₂) = ∫ z, id z ∂ν₁₂ from rfl,
      integral_map hm_add.aemeasurable aestronglyMeasurable_id]
    have h1' : Integrable (fun p : ℝ × ℝ => p.1) (ν₁.prod ν₂) := hw₁.comp_fst ν₂
    have h2' : Integrable (fun p : ℝ × ℝ => p.2) (ν₁.prod ν₂) := hw₂.comp_snd ν₁
    change ∫ p : ℝ × ℝ, p.1 + p.2 ∂(ν₁.prod ν₂) = m₁ + m₂
    rw [integral_add h1' h2', integral_prod _ h1', integral_prod _ h2']
    simp [m₁, m₂]
  have hzero₁ : ∫ w, (w - m₁) ∂ν₁ = 0 := by
    rw [integral_sub hw₁ (integrable_const m₁), integral_const, probReal_univ, one_smul, sub_self]
  have hzero₂ : ∫ w, (w - m₂) ∂ν₂ = 0 := by
    rw [integral_sub hw₂ (integrable_const m₂), integral_const, probReal_univ, one_smul, sub_self]
  have hf₁ : Integrable (fun p : ℝ × ℝ => (p.1 - m₁) ^ 2) (ν₁.prod ν₂) := hsq₁.comp_fst ν₂
  have hf₂ : Integrable (fun p : ℝ × ℝ => (p.2 - m₂) ^ 2) (ν₁.prod ν₂) := hsq₂.comp_snd ν₁
  have hcross : Integrable (fun p : ℝ × ℝ => 2 * ((p.1 - m₁) * (p.2 - m₂))) (ν₁.prod ν₂) :=
    ((hw₁.sub (integrable_const m₁)).mul_prod (hw₂.sub (integrable_const m₂))).const_mul 2
  have hsum_sq : Integrable (fun p : ℝ × ℝ => (p.1 + p.2 - (m₁ + m₂)) ^ 2) (ν₁.prod ν₂) := by
    have hrew : (fun p : ℝ × ℝ => (p.1 + p.2 - (m₁ + m₂)) ^ 2) =
        fun p => ((p.1 - m₁) ^ 2 + 2 * ((p.1 - m₁) * (p.2 - m₂))) + (p.2 - m₂) ^ 2 := by
      ext p; ring
    rw [hrew]
    exact (hf₁.add hcross).add hf₂
  have hval : ∫ p, (p.1 + p.2 - (m₁ + m₂)) ^ 2 ∂(ν₁.prod ν₂) =
      (∫ w, (w - m₁) ^ 2 ∂ν₁) + (∫ w, (w - m₂) ^ 2 ∂ν₂) := by
    have hrew : (fun p : ℝ × ℝ => (p.1 + p.2 - (m₁ + m₂)) ^ 2) =
        fun p => ((p.1 - m₁) ^ 2 + 2 * ((p.1 - m₁) * (p.2 - m₂))) + (p.2 - m₂) ^ 2 := by
      ext p; ring
    have hsum1 : Integrable (fun p : ℝ × ℝ => (p.1 - m₁) ^ 2 + 2 * ((p.1 - m₁) * (p.2 - m₂))) (ν₁.prod ν₂) :=
      hf₁.add hcross
    rw [hrew, integral_add hsum1 hf₂, integral_add hf₁ hcross]
    have hI1 : ∫ p, (p.1 - m₁) ^ 2 ∂(ν₁.prod ν₂) = ∫ w, (w - m₁) ^ 2 ∂ν₁ := by
      rw [integral_prod _ hf₁]; simp
    have hI2 : ∫ p, (p.2 - m₂) ^ 2 ∂(ν₁.prod ν₂) = ∫ w, (w - m₂) ^ 2 ∂ν₂ := by
      rw [integral_prod _ hf₂]; simp
    have hIc : ∫ p, 2 * ((p.1 - m₁) * (p.2 - m₂)) ∂(ν₁.prod ν₂) = 0 := by
      rw [integral_const_mul,
        integral_prod_mul (f := fun x : ℝ => x - m₁) (g := fun y : ℝ => y - m₂),
        hzero₁, zero_mul, mul_zero]
    rw [hI1, hI2, hIc, add_zero]
  unfold varENN
  have hm_sub : Measurable (fun w : ℝ => ENNReal.ofReal ((w - (m₁ + m₂)) ^ 2)) := by fun_prop
  rw [hmean, lintegral_map hm_sub hm_add]
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hsq₁ (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hsq₂ (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    hval, ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)]

lemma mmse_eq_lintegral_varENN {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ) (X : Ω → β)
    (hW : Measurable W) (hX : Measurable X) :
    mmse P W X = ∫⁻ x, varENN (condDistrib W X P x) ∂(P.map X) := by
  unfold mmse varENN
  set f : β → ℝ := fun x => ∫ w, w ∂(condDistrib W X P x)
  have hf_meas : Measurable f :=
    (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
  have hmeas_h : Measurable (fun p : β × ℝ => ENNReal.ofReal ((p.2 - f p.1) ^ 2)) :=
    ((measurable_snd.sub (hf_meas.comp measurable_fst)).pow_const 2).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal ((W ω - f (X ω)) ^ 2) ∂P
    _ = ∫⁻ p, ENNReal.ofReal ((p.2 - f p.1) ^ 2) ∂(P.map (fun ω => (X ω, W ω))) :=
        (lintegral_map hmeas_h (hX.prodMk hW)).symm
    _ = ∫⁻ p, ENNReal.ofReal ((p.2 - f p.1) ^ 2) ∂((P.map X) ⊗ₘ condDistrib W X P) := by
        rw [compProd_map_condDistrib hW.aemeasurable]
    _ = ∫⁻ x, ∫⁻ w, ENNReal.ofReal ((w - f x) ^ 2) ∂(condDistrib W X P x) ∂(P.map X) :=
        Measure.lintegral_compProd hmeas_h

end FisherInfoIneqM4

open FisherInfoIneqM4

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N₁ N₂ W₁ W₂ X₁ X₂ : Ω → ℝ)
    (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hind : iIndepFun ![N₁, N₂, W₁, W₂] P)
    (hW₁law : P.map W₁ = gaussianReal 0 1) (hW₂law : P.map W₂ = gaussianReal 0 1)
    (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hX₁ : ∀ ω, X₁ ω = N₁ ω + Real.sqrt (a * t) * W₁ ω)
    (hX₂ : ∀ ω, X₂ ω = N₂ ω + Real.sqrt (b * t) * W₂ ω) :
    mmse P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) = mmse P N₁ X₁ + mmse P N₂ X₂ := by
  have hX₁_eq : X₁ = fun ω => N₁ ω + Real.sqrt (a * t) * W₁ ω := funext hX₁
  have hX₂_eq : X₂ = fun ω => N₂ ω + Real.sqrt (b * t) * W₂ ω := funext hX₂
  have hX₁_meas : Measurable X₁ := by rw [hX₁_eq]; exact hN₁.add (measurable_const.mul hW₁)
  have hX₂_meas : Measurable X₂ := by rw [hX₂_eq]; exact hN₂.add (measurable_const.mul hW₂)
  -- Show (X₁, N₁) and (X₂, N₂) are independent
  have hmeas_fam : ∀ i : Fin 4, Measurable (![N₁, N₂, W₁, W₂] i) := by
    intro i; fin_cases i <;> assumption
  have hind_pairs : IndepFun (fun ω => (X₁ ω, N₁ ω)) (fun ω => (X₂ ω, N₂ ω)) P := by
    set S : Finset (Fin 4) := {0, 2}
    set T : Finset (Fin 4) := {1, 3}
    have hdisj : Disjoint S T := by decide
    have hST := hind.indepFun_finset S T hdisj hmeas_fam
    let φ₁ : (S → ℝ) → ℝ × ℝ := fun f => (f ⟨0, by decide⟩ + Real.sqrt (a * t) * f ⟨2, by decide⟩, f ⟨0, by decide⟩)
    let φ₂ : (T → ℝ) → ℝ × ℝ := fun f => (f ⟨1, by decide⟩ + Real.sqrt (b * t) * f ⟨3, by decide⟩, f ⟨1, by decide⟩)
    have hφ₁ : Measurable φ₁ := by fun_prop
    have hφ₂ : Measurable φ₂ := by fun_prop
    have hcomp := hST.comp hφ₁ hφ₂
    convert hcomp using 1
    · ext ω <;> simp [φ₁, hX₁ ω]
    · ext ω <;> simp [φ₂, hX₂ ω]
  have hind_X : IndepFun X₁ X₂ P := hind_pairs.comp measurable_fst measurable_fst
  have hmap_X : P.map (fun ω => (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁_meas.aemeasurable hX₂_meas.aemeasurable).mp hind_X
  have hmap_pairs : P.map (fun ω => ((X₁ ω, N₁ ω), (X₂ ω, N₂ ω))) =
      (P.map (fun ω => (X₁ ω, N₁ ω))).prod (P.map (fun ω => (X₂ ω, N₂ ω))) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX₁_meas.prodMk hN₁).aemeasurable
      (hX₂_meas.prodMk hN₂).aemeasurable).mp hind_pairs
  set μ₁ := P.map X₁
  set μ₂ := P.map X₂
  have : IsProbabilityMeasure μ₁ := Measure.isProbabilityMeasure_map hX₁_meas.aemeasurable
  have : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map hX₂_meas.aemeasurable
  set κ₁ : Kernel ℝ ℝ := condDistrib N₁ X₁ P
  set κ₂ : Kernel ℝ ℝ := condDistrib N₂ X₂ P
  set K : Kernel (ℝ × ℝ) ℝ :=
    ((κ₁.comap Prod.fst measurable_fst) ×ₖ (κ₂.comap Prod.snd measurable_snd)).map
      (fun p : ℝ × ℝ => p.1 + p.2)
  have hK_apply : ∀ p : ℝ × ℝ, K p = ((κ₁ p.1).prod (κ₂ p.2)).map (fun q : ℝ × ℝ => q.1 + q.2) := by
    intro p
    have hm_add : Measurable (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
    rw [Kernel.map_apply _ hm_add, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  -- Show P.map ((X₁, X₂), N₁ + N₂) = (P.map (X₁, X₂)) ⊗ₘ K
  have hcompProd : P.map (fun ω => ((X₁ ω, X₂ ω), N₁ ω + N₂ ω)) =
      (P.map (fun ω => (X₁ ω, X₂ ω))) ⊗ₘ K := by
    rw [hmap_X]
    ext E hE
    have hm_tuple : Measurable (fun ω => ((X₁ ω, X₂ ω), N₁ ω + N₂ ω)) :=
      (hX₁_meas.prodMk hX₂_meas).prodMk (hN₁.add hN₂)
    rw [Measure.compProd_apply hE, Measure.map_apply hm_tuple hE]
    let ψ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun q => ((q.1.1, q.2.1), q.1.2 + q.2.2)
    have hψ : Measurable ψ :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
    have hpre : (fun ω => ((X₁ ω, X₂ ω), N₁ ω + N₂ ω)) ⁻¹' E =
        (fun ω => ((X₁ ω, N₁ ω), (X₂ ω, N₂ ω))) ⁻¹' (ψ ⁻¹' E) := rfl
    rw [hpre, ← Measure.map_apply ((hX₁_meas.prodMk hN₁).prodMk (hX₂_meas.prodMk hN₂)) (hψ hE),
      hmap_pairs, ← compProd_map_condDistrib hN₁.aemeasurable,
      ← compProd_map_condDistrib hN₂.aemeasurable]
    rw [← lintegral_indicator_one (hψ hE)]
    have hm1 : Measurable ((ψ ⁻¹' E).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)) :=
      measurable_one.indicator (hψ hE)
    rw [lintegral_prod _ hm1.aemeasurable]
    have hinner1 : ∀ q₁ : ℝ × ℝ,
        ∫⁻ q₂, (ψ ⁻¹' E).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (q₁, q₂) ∂(μ₂ ⊗ₘ κ₂) =
        ∫⁻ x₂, ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((q₁.1, x₂), q₁.2 + n₂) ∂(κ₂ x₂) ∂μ₂ := by
      intro q₁
      have hm2 : Measurable (fun q₂ : ℝ × ℝ =>
          (ψ ⁻¹' E).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (q₁, q₂)) :=
        hm1.comp (measurable_const.prodMk measurable_id)
      rw [Measure.lintegral_compProd hm2]
      rfl
    change ∫⁻ q₁, ∫⁻ q₂, (ψ ⁻¹' E).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (q₁, q₂) ∂(μ₂ ⊗ₘ κ₂) ∂(μ₁ ⊗ₘ κ₁) = _
    simp_rw [hinner1]
    have hm_outer : Measurable (fun q₁ : ℝ × ℝ =>
        ∫⁻ x₂, ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((q₁.1, x₂), q₁.2 + n₂) ∂(κ₂ x₂) ∂μ₂) := by
      have hmE : Measurable (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (n₂ : ℝ) =>
          E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((p.1.1, p.2), p.1.2 + n₂)) :=
        (measurable_one.indicator hE).comp
          (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add measurable_snd))
      exact (Measurable.lintegral_kernel_prod_right (κ := κ₂.comap Prod.snd measurable_snd) hmE).lintegral_prod_right'
    rw [Measure.lintegral_compProd hm_outer]
    -- Now swap n₁ and x₂
    have hswap : ∀ x₁ : ℝ,
        ∫⁻ n₁, ∫⁻ x₂, ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((x₁, x₂), n₁ + n₂) ∂(κ₂ x₂) ∂μ₂ ∂(κ₁ x₁) =
        ∫⁻ x₂, ∫⁻ n₁, ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((x₁, x₂), n₁ + n₂) ∂(κ₂ x₂) ∂(κ₁ x₁) ∂μ₂ := by
      intro x₁
      have hm_mid : Measurable (fun r : ℝ × ℝ =>
          ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((x₁, r.2), r.1 + n₂) ∂(κ₂ r.2)) := by
        have hmE' : Measurable (Function.uncurry fun (r : ℝ × ℝ) (n₂ : ℝ) =>
            E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((x₁, r.2), r.1 + n₂)) :=
          (measurable_one.indicator hE).comp
            ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
              ((measurable_fst.comp measurable_fst).add measurable_snd))
        exact Measurable.lintegral_kernel_prod_right (κ := κ₂.comap Prod.snd measurable_snd) hmE'
      exact lintegral_lintegral_swap hm_mid.aemeasurable
    simp_rw [hswap]
    have hinnerK : ∀ x₁ x₂ : ℝ,
        ∫⁻ n₁, ∫⁻ n₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((x₁, x₂), n₁ + n₂) ∂(κ₂ x₂) ∂(κ₁ x₁) =
        K (x₁, x₂) (Prod.mk (x₁, x₂) ⁻¹' E) := by
      intro x₁ x₂
      have hm_add : Measurable (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
      rw [hK_apply (x₁, x₂), Measure.map_apply hm_add (measurable_prodMk_left hE)]
      rw [← lintegral_indicator_one (hm_add (measurable_prodMk_left hE)),
        lintegral_prod _ (measurable_one.indicator (hm_add (measurable_prodMk_left hE))).aemeasurable]
      rfl
    simp_rw [hinnerK]
    rw [← lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hE).aemeasurable]
  have hcond_ae : condDistrib (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) P =ᵐ[μ₁.prod μ₂] K := by
    rw [← hmap_X]
    exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (hX₁_meas.prodMk hX₂_meas) (hN₁.add hN₂) hcompProd
  rw [mmse_eq_lintegral_varENN P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) (hN₁.add hN₂)
        (hX₁_meas.prodMk hX₂_meas),
      mmse_eq_lintegral_varENN P N₁ X₁ hN₁ hX₁_meas,
      mmse_eq_lintegral_varENN P N₂ X₂ hN₂ hX₂_meas,
      hmap_X]
  calc ∫⁻ p, varENN (condDistrib (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) P p) ∂(μ₁.prod μ₂)
    _ = ∫⁻ p, varENN (K p) ∂(μ₁.prod μ₂) :=
        lintegral_congr_ae (hcond_ae.mono fun p hp => by dsimp only; rw [hp])
    _ = ∫⁻ p, (varENN (κ₁ p.1) + varENN (κ₂ p.2)) ∂(μ₁.prod μ₂) := by
        congr 1; ext p
        rw [hK_apply p, varENN_conv (κ₁ p.1) (κ₂ p.2)]
    _ = (∫⁻ p, varENN (κ₁ p.1) ∂(μ₁.prod μ₂)) + (∫⁻ p, varENN (κ₂ p.2) ∂(μ₁.prod μ₂)) := by
        have hm_v1 : Measurable (fun x₁ : ℝ => varENN (κ₁ x₁)) := by
          have hf1 : Measurable (fun x₁ : ℝ => ∫ w, w ∂(κ₁ x₁)) :=
            (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
          have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 - ∫ w, w ∂(κ₁ p.1)) ^ 2)) :=
            ((measurable_snd.sub (hf1.comp measurable_fst)).pow_const 2).ennreal_ofReal
          exact hm1.lintegral_kernel_prod_right
        exact lintegral_add_left (hm_v1.comp measurable_fst) _
    _ = (∫⁻ x₁, varENN (κ₁ x₁) ∂μ₁) + (∫⁻ x₂, varENN (κ₂ x₂) ∂μ₂) := by
        have hm_v1 : Measurable (fun x₁ : ℝ => varENN (κ₁ x₁)) := by
          have hf1 : Measurable (fun x₁ : ℝ => ∫ w, w ∂(κ₁ x₁)) :=
            (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
          have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 - ∫ w, w ∂(κ₁ p.1)) ^ 2)) :=
            ((measurable_snd.sub (hf1.comp measurable_fst)).pow_const 2).ennreal_ofReal
          exact hm1.lintegral_kernel_prod_right
        have hm_v2 : Measurable (fun x₂ : ℝ => varENN (κ₂ x₂)) := by
          have hf2 : Measurable (fun x₂ : ℝ => ∫ w, w ∂(κ₂ x₂)) :=
            (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
          have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 - ∫ w, w ∂(κ₂ p.1)) ^ 2)) :=
            ((measurable_snd.sub (hf2.comp measurable_fst)).pow_const 2).ennreal_ofReal
          exact hm2.lintegral_kernel_prod_right
        have hm_v1' : Measurable (fun p : ℝ × ℝ => varENN (κ₁ p.1)) := hm_v1.comp measurable_fst
        have hm_v2' : Measurable (fun p : ℝ × ℝ => varENN (κ₂ p.2)) := hm_v2.comp measurable_snd
        rw [lintegral_prod _ hm_v1'.aemeasurable, lintegral_prod _ hm_v2'.aemeasurable]
        simp [lintegral_const, measure_univ]
