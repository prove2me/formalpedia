-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:44.720103+00:00
-- url     : https://prove2.me/submissions/31008266-1e8b-4ba2-8da3-2601944c5c76

import Mathlib
import Definitions.hex_d2.hex_b3.Def_KallMayerSLP_ValueOfInfo_IsEVOptimal
import Definitions.hex_e7.hex_49.Def_KallMayerSLP_ValueOfInfo_EEV
import Definitions.hex_08.hex_b4.Def_KallMayerSLP_ValueOfInfo_RS
import Definitions.hex_a8.hex_df.Def_KallMayerSLP_ValueOfInfo_WS
import Theorems.hex_86.hex_eb.Thm_KallMayerSLP_ValueOfInfo_lpValue_jensen
import Theorems.hex_e7.hex_62.Thm_KallMayerSLP_ValueOfInfo_lpValue_measurable

open MeasureTheory Matrix
open KallMayerSLP.ValueOfInfo

lemma KMS22_le_add_sInf (a : ℝ) (g : EReal) (S : Set EReal) (h : ∀ s ∈ S, g ≤ (a : EReal) + s) :
    g ≤ (a : EReal) + sInf S := by
  have h1 : g - (a : EReal) ≤ sInf S := le_sInf fun s hs =>
    (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))).2
      (by rw [add_comm]; exact h s hs)
  have h2 := (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).1 h1
  rwa [add_comm] at h2

lemma KMS22_gamma_le {r n₁ m₁ n₂ m₂ : ℕ} (P : TwoStageSLP r n₁ m₁ n₂ m₂) (x : Fin n₁ → ℝ)
    (hx : x ∈ firstStageSet P) (ξ : Fin r → ℝ) :
    gamma P ξ ≤ ((P.c ⬝ᵥ x : ℝ) : EReal) + recourse P x ξ := by
  unfold recourse StochasticProg.RecourseKKT.secondStageValue
  apply KMS22_le_add_sInf
  rintro _ ⟨y, ⟨hy, hWy⟩, rfl⟩
  unfold gamma
  refine sInf_le ⟨(x, y), ⟨hx.1, ?_, hx.2, hy⟩, ?_⟩
  · simp only; rw [hWy]; abel
  · simp only [EReal.coe_add]

lemma KMS22_eExp_mono {r : ℕ} (μ : Measure (Fin r → ℝ)) (f g : (Fin r → ℝ) → EReal)
    (hfg : ∀ ξ, f ξ ≤ g ξ) : eExp μ f ≤ eExp μ g := by
  unfold eExp
  by_cases hg : ∫⁻ ξ, (g ξ).toENNReal ∂μ = ⊤
  · rw [if_pos hg]; exact le_top
  have h1 : ∫⁻ ξ, (f ξ).toENNReal ∂μ ≤ ∫⁻ ξ, (g ξ).toENNReal ∂μ :=
    lintegral_mono fun ξ => EReal.toENNReal_le_toENNReal (hfg ξ)
  have hf : ¬ ∫⁻ ξ, (f ξ).toENNReal ∂μ = ⊤ := fun h => hg (top_le_iff.1 (h ▸ h1))
  rw [if_neg hg, if_neg hf]
  have h2 : ∫⁻ ξ, (-g ξ).toENNReal ∂μ ≤ ∫⁻ ξ, (-f ξ).toENNReal ∂μ :=
    lintegral_mono fun ξ => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hfg ξ))
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 h1)
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 h2)

lemma KMS22_pointwise (a : ℝ) (v : EReal) :
    ((a : EReal) + v).toENNReal + (-v).toENNReal + ENNReal.ofReal (-a) =
      (-((a : EReal) + v)).toENNReal + v.toENNReal + ENNReal.ofReal a := by
  induction v using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    have e : ∀ u : ℝ, ((u : ℝ) : EReal).toENNReal = ENNReal.ofReal u := fun u => by
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top u), EReal.toReal_coe]
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, e, e, e, e]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_ofReal']
    have h1 := max_zero_sub_max_neg_zero_eq_self (a + x)
    have h2 := max_zero_sub_max_neg_zero_eq_self x
    have h3 := max_zero_sub_max_neg_zero_eq_self a
    linarith

lemma KMS22_eExp_add_const_le {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (a : ℝ) (Q : (Fin r → ℝ) → EReal) (hQ : Measurable Q) :
    eExp μ (fun ξ => (a : EReal) + Q ξ) ≤ (a : EReal) + eExp μ Q := by
  unfold eExp
  by_cases hQt : ∫⁻ ξ, (Q ξ).toENNReal ∂μ = ⊤
  · rw [if_pos hQt, EReal.coe_add_top]; exact le_top
  rw [if_neg hQt]
  have mP : Measurable fun ξ => ((a : EReal) + Q ξ).toENNReal :=
    measurable_ereal_toENNReal.comp ((Monotone.measurable (f := fun x : EReal => (a : EReal) + x)
      fun x y hxy => add_le_add le_rfl hxy).comp hQ)
  have mN : Measurable fun ξ => (-((a : EReal) + Q ξ)).toENNReal :=
    measurable_ereal_toENNReal.comp ((Antitone.measurable (f := fun x : EReal => -((a : EReal) + x)) fun x y hxy =>
      EReal.neg_le_neg_iff.2 (add_le_add le_rfl hxy)).comp hQ)
  have mQp : Measurable fun ξ => (Q ξ).toENNReal := measurable_ereal_toENNReal.comp hQ
  have mQn : Measurable fun ξ => (-Q ξ).toENNReal :=
    measurable_ereal_toENNReal.comp ((Antitone.measurable (f := fun x : EReal => -x) fun x y hxy => EReal.neg_le_neg_iff.2 hxy).comp hQ)
  set Pp := ∫⁻ ξ, ((a : EReal) + Q ξ).toENNReal ∂μ
  set Pn := ∫⁻ ξ, (-((a : EReal) + Q ξ)).toENNReal ∂μ
  set Qp := ∫⁻ ξ, (Q ξ).toENNReal ∂μ
  set Qn := ∫⁻ ξ, (-Q ξ).toENNReal ∂μ
  have hid : Pp + Qn + ENNReal.ofReal (-a) = Pn + Qp + ENNReal.ofReal a := by
    have := congrArg (fun F : (Fin r → ℝ) → ENNReal => ∫⁻ ξ, F ξ ∂μ)
      (funext (fun ξ => KMS22_pointwise a (Q ξ)))
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_add_left mP, lintegral_add_left mN, lintegral_const, lintegral_const,
      measure_univ, mul_one, mul_one] at this
    exact this
  have hPp : Pp ≠ ⊤ := by
    have hle : Pp ≤ ENNReal.ofReal a + Qp := by
      calc Pp ≤ ∫⁻ ξ, (ENNReal.ofReal a + (Q ξ).toENNReal) ∂μ := by
            apply lintegral_mono; intro ξ
            have := EReal.toENNReal_add_le (x := (a : EReal)) (y := Q ξ)
            rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top a), EReal.toReal_coe] at this
        _ = ENNReal.ofReal a + Qp := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hQt⟩) hle
  rw [if_neg hPp]
  by_cases hQn : Qn = ⊤
  · have hPn : Pn = ⊤ := by
      rw [hQn] at hid
      simp only [add_top, top_add] at hid
      by_contra hne
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hne, hQt⟩, ENNReal.ofReal_ne_top⟩) hid.symm
    rw [hPn, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hPn : Pn ≠ ⊤ := by
    intro hPn
    rw [hPn] at hid
    simp only [top_add] at hid
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hPp, hQn⟩, ENNReal.ofReal_ne_top⟩) hid
  have hr := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPp, hQn⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hPp hQn, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPn, hQt⟩)
    ENNReal.ofReal_ne_top, ENNReal.toReal_add hPn hQt, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal'] at hr
  have h3 := max_zero_sub_max_neg_zero_eq_self a
  rw [← EReal.coe_ennreal_toReal hPp, ← EReal.coe_ennreal_toReal hPn,
    ← EReal.coe_ennreal_toReal hQt, ← EReal.coe_ennreal_toReal hQn, ← EReal.coe_sub,
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

lemma KMS22_affine_integral {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ) (a : ℝ) (b : Fin r → ℝ) :
    Integrable (fun ξ : Fin r → ℝ => a + ∑ j, ξ j * b j) μ ∧
      ∫ ξ, (a + ∑ j, ξ j * b j) ∂μ = a + ∑ j, xiBar μ j * b j := by
  have hi : ∀ j, Integrable (fun ξ : Fin r → ℝ => ξ j * b j) μ :=
    fun j => ((hξ j).integrable one_le_two).mul_const (b j)
  have hs : Integrable (fun ξ : Fin r → ℝ => ∑ j, ξ j * b j) μ :=
    integrable_finsetSum _ fun j _ => hi j
  refine ⟨(integrable_const a).add hs, ?_⟩
  rw [integral_add (integrable_const a) hs, integral_const, integral_finsetSum _ fun j _ => hi j]
  simp only [probReal_univ, one_smul, xiBar]
  congr 1; congr 1; funext j
  exact integral_mul_const _ _

lemma KMS22_RS_le_EEV {r n₁ m₁ n₂ m₂ : ℕ} (P : TwoStageSLP r n₁ m₁ n₂ m₂)
    (μ : Measure (Fin r → ℝ)) (xhat : Fin n₁ → ℝ) (hx : IsEVOptimal P μ xhat) :
    RS P μ ≤ EEV P μ xhat := by
  obtain ⟨yhat, hA, -, hx0, -, -⟩ := hx
  unfold RS EEV
  exact iInf₂_le xhat ⟨hA, hx0⟩

theorem solution {r n₁ m₁ n₂ m₂ : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ) :
    (∀ P : TwoStageSLP r n₁ m₁ n₂ m₂,
        WS P μ ≤ RS P μ ∧ ∀ xhat, IsEVOptimal P μ xhat → RS P μ ≤ EEV P μ xhat) ∧
    (∀ (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ) (c : Fin n₁ → ℝ)
        (T₀ : Matrix (Fin m₂) (Fin n₁) ℝ) (Tc : Fin r → Matrix (Fin m₂) (Fin n₁) ℝ)
        (W : Matrix (Fin m₂) (Fin n₂) ℝ) (h₀ : Fin m₂ → ℝ) (hc : Fin r → Fin m₂ → ℝ)
        (q : Fin n₂ → ℝ),
        let P := TwoStageSLP.ofRandomTh A b c T₀ Tc W h₀ hc q
        EV P μ ≤ RS P μ ∧ ∀ xhat, IsEVOptimal P μ xhat → RS P μ ≤ EEV P μ xhat) := by
  refine ⟨fun P => ⟨?_, fun xhat hx => KMS22_RS_le_EEV P μ xhat hx⟩, ?_⟩
  · unfold WS RS
    refine le_iInf₂ fun x hx => ?_
    have hcW : Continuous fun ξ : Fin r → ℝ => P.W ξ := by unfold TwoStageSLP.W; fun_prop
    have hcq : Continuous fun ξ : Fin r → ℝ => P.q ξ := by unfold TwoStageSLP.q; fun_prop
    have hch : Continuous fun ξ : Fin r → ℝ => P.h ξ := by unfold TwoStageSLP.h; fun_prop
    have hcT : Continuous fun ξ : Fin r → ℝ => P.T ξ := by unfold TwoStageSLP.T; fun_prop
    have hmeas : Measurable fun ξ => recourse P x ξ := by
      unfold recourse StochasticProg.RecourseKKT.secondStageValue
      exact lpValue_measurable (fun ξ => P.W ξ) (fun ξ => P.q ξ) (fun ξ => P.h ξ - P.T ξ *ᵥ x)
        hcW hcq (hch.sub (hcT.matrix_mulVec continuous_const))
    calc eExp μ (gamma P) ≤ eExp μ (fun ξ => ((P.c ⬝ᵥ x : ℝ) : EReal) + recourse P x ξ) :=
          KMS22_eExp_mono μ _ _ fun ξ => KMS22_gamma_le P x hx ξ
      _ ≤ _ := KMS22_eExp_add_const_le μ _ _ hmeas
  · intro A b c T₀ Tc W h₀ hc q P
    refine ⟨?_, fun xhat hx => KMS22_RS_le_EEV P μ xhat hx⟩
    unfold RS
    refine le_iInf₂ fun x hx => ?_
    have hW : ∀ ξ, P.W ξ = W := fun ξ => by simp [P, TwoStageSLP.W, TwoStageSLP.ofRandomTh]
    have hq : ∀ ξ, P.q ξ = q := fun ξ => by simp [P, TwoStageSLP.q, TwoStageSLP.ofRandomTh]
    set z : (Fin r → ℝ) → Fin m₂ → ℝ := fun ξ => P.h ξ - P.T ξ *ᵥ x with hzdef
    have hz : ∀ ξ i, z ξ i = (h₀ i - (T₀ *ᵥ x) i) + ∑ j, ξ j * (hc j i - (Tc j *ᵥ x) i) := by
      intro ξ i
      simp only [hzdef, P, TwoStageSLP.h, TwoStageSLP.T, TwoStageSLP.ofRandomTh, add_mulVec,
        sum_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      try ring
    have hzi : ∀ i, Integrable (fun ξ => z ξ i) μ := fun i => by
      simpa only [hz] using (KMS22_affine_integral μ hξ _ (fun j => hc j i - (Tc j *ᵥ x) i)).1
    have hzbar : (fun i => ∫ ξ, z ξ i ∂μ) = z (xiBar μ) := by
      funext i
      simpa only [hz] using (KMS22_affine_integral μ hξ _ (fun j => hc j i - (Tc j *ᵥ x) i)).2
    have hrec : ∀ ξ', recourse P x ξ' = sInf ((fun y : Fin n₂ → ℝ => ((q ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ W *ᵥ y = z ξ'}) := by
      intro ξ'
      unfold recourse StochasticProg.RecourseKKT.secondStageValue
      rw [hW, hq]
    have hJ := lpValue_jensen W q μ z hzi
    rw [hzbar, ← hrec, show (fun ξ => sInf ((fun y : Fin n₂ → ℝ => ((q ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ W *ᵥ y = z ξ})) = fun ξ => recourse P x ξ from funext fun ξ => (hrec ξ).symm]
      at hJ
    calc EV P μ ≤ ((P.c ⬝ᵥ x : ℝ) : EReal) + recourse P x (xiBar μ) := KMS22_gamma_le P x hx _
      _ ≤ _ := add_le_add le_rfl hJ
