-- Prove2me | solution 1 for ReputationExit.assumption_3_logistic_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:48:33.771313+00:00
-- url     : https://prove2.me/submissions/a838252e-a767-4c5a-8654-fc64d0d56538

import Mathlib
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_c8.hex_35.Thm_ReputationExit_assumption_3_prior_differentiable

set_option autoImplicit false



namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The logistic density `q(e) = 1/(4 cosh²(e/2))`. -/
def qL (e : ℝ) : ℝ := 1 / (4 * cosh (e / 2) ^ 2)

lemma den_pos (e : ℝ) : 0 < 4 * cosh (e / 2) ^ 2 := by have := cosh_pos (e / 2); positivity

lemma qL_pos (e : ℝ) : 0 < qL e := by unfold qL; have := den_pos e; positivity

lemma qL_le (e : ℝ) : qL e ≤ 1 / 4 := by
  unfold qL
  have h1 := one_le_cosh (e / 2)
  rw [div_le_div_iff₀ (den_pos e) (by norm_num)]
  nlinarith

lemma qL_symm (e : ℝ) : qL (-e) = qL e := by
  unfold qL; rw [show -e / 2 = -(e / 2) by ring, cosh_neg]

lemma qL_cont : Continuous qL := by
  unfold qL
  exact continuous_const.div (continuous_const.mul ((continuous_cosh.comp
    (continuous_id.div_const 2)).pow 2)) (fun e => (den_pos e).ne')

/-- derivative of `qL` -/
def qL' (e : ℝ) : ℝ := -(4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) /
  (4 * cosh (e / 2) ^ 2) ^ 2

lemma qL_hasDeriv (e : ℝ) : HasDerivAt qL (qL' e) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) e := by
    simpa using (hasDerivAt_id e).div_const 2
  have h2 : HasDerivAt (fun e : ℝ => cosh (e / 2)) (sinh (e / 2) * (1 / 2)) e := h1.cosh
  have h3 : HasDerivAt (fun e : ℝ => 4 * cosh (e / 2) ^ 2)
      (4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) e := by
    have := (h2.pow 2).const_mul 4
    simpa [pow_one, Nat.cast_ofNat] using this
  have := h3.inv (den_pos e).ne'
  have hq : qL = fun e => (4 * cosh (e / 2) ^ 2)⁻¹ := funext fun e => one_div _
  rw [hq]; exact this

lemma qL'_abs_le (e : ℝ) : |qL' e| ≤ 1 := by
  unfold qL'
  have hc := cosh_pos (e / 2)
  have hc1 := one_le_cosh (e / 2)
  have hs : |sinh (e / 2)| ≤ cosh (e / 2) := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (x := -(e / 2)); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  have hd := den_pos e
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (4 * cosh (e / 2) ^ 2) ^ 2),
    div_le_one (by positivity)]
  rw [abs_neg]
  have e1 : |4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))| =
      4 * cosh (e / 2) * |sinh (e / 2)| := by
    rw [show 4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2))) =
      (4 * cosh (e / 2)) * sinh (e / 2) by ring, abs_mul, abs_of_pos (by positivity)]
  rw [e1]
  have : 4 * cosh (e / 2) * |sinh (e / 2)| ≤ 4 * cosh (e / 2) * cosh (e / 2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hD : 4 ≤ 4 * cosh (e / 2) ^ 2 := by nlinarith
  calc 4 * cosh (e / 2) * |sinh (e / 2)| ≤ 4 * cosh (e / 2) ^ 2 := by nlinarith
    _ ≤ (4 * cosh (e / 2) ^ 2) ^ 2 := by nlinarith

lemma qL_diff : Differentiable ℝ qL := fun e => (qL_hasDeriv e).differentiableAt

/-- `qL e ≤ 1/(1+e²)`. -/
lemma qL_le_inv (e : ℝ) : qL e ≤ (1 + e ^ 2)⁻¹ := by
  unfold qL
  rw [one_div]
  apply inv_anti₀ (by positivity)
  have h := cosh_sq (e / 2)
  have hs : |e / 2| ≤ |sinh (e / 2)| := by
    rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg _)
  have : (e / 2) ^ 2 ≤ sinh (e / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (sinh _)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

lemma qL_integrable : Integrable qL :=
  integrable_inv_one_add_sq.mono' qL_cont.aestronglyMeasurable
    (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_pos (qL_pos e)]; exact qL_le_inv e)

/-- antiderivative `F(e) = tanh(e/2)/2`. -/
def FL (e : ℝ) : ℝ := sinh (e / 2) / (2 * cosh (e / 2))

lemma FL_hasDeriv (e : ℝ) : HasDerivAt FL (qL e) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) e := by
    simpa using (hasDerivAt_id e).div_const 2
  have hs : HasDerivAt (fun e : ℝ => sinh (e / 2)) (cosh (e / 2) * (1 / 2)) e := h1.sinh
  have hc : HasDerivAt (fun e : ℝ => 2 * cosh (e / 2)) (2 * (sinh (e / 2) * (1 / 2))) e :=
    h1.cosh.const_mul 2
  have hc0 : 2 * cosh (e / 2) ≠ 0 := by have := cosh_pos (e / 2); positivity
  have := hs.div hc hc0
  have key : HasDerivAt FL ((cosh (e / 2) * (1 / 2) * (2 * cosh (e / 2)) - sinh (e / 2) *
      (2 * (sinh (e / 2) * (1 / 2)))) / (2 * cosh (e / 2)) ^ 2) e := this
  convert key using 1
  rw [show cosh (e / 2) * (1 / 2) * (2 * cosh (e / 2)) - sinh (e / 2) *
      (2 * (sinh (e / 2) * (1 / 2))) = 1 by nlinarith [cosh_sq (e / 2)]]
  unfold qL; ring

lemma FL_eq (e : ℝ) : FL e = (1 - exp (-e)) / (2 * (1 + exp (-e))) := by
  unfold FL
  rw [sinh_eq, cosh_eq]
  have h1 : exp (e / 2) ≠ 0 := (exp_pos _).ne'
  have h2 : exp (-e) = exp (-(e / 2)) * exp (-(e / 2)) := by rw [← exp_add]; ring_nf
  have h3 : exp (e / 2) * exp (-(e / 2)) = 1 := by rw [← exp_add]; simp
  rw [h2]
  have hp : 0 < exp (-(e / 2)) := exp_pos _
  have hq : 0 < exp (e / 2) := exp_pos _
  field_simp
  nlinarith [h3]

lemma FL_top : Tendsto FL atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun e : ℝ => exp (-e)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div
    ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add h))
    (by norm_num)
  simp only [sub_zero, add_zero, mul_one] at this
  refine this.congr (fun e => (FL_eq e).symm)

lemma FL_odd (e : ℝ) : FL (-e) = - FL e := by
  unfold FL; rw [show -e / 2 = -(e / 2) by ring, sinh_neg, cosh_neg]; ring

lemma FL_bot : Tendsto FL atBot (𝓝 (-(1 / 2))) := by
  have : Tendsto (fun e => - FL (-e)) atBot (𝓝 (-(1 / 2))) :=
    (FL_top.comp tendsto_neg_atBot_atTop).neg
  refine this.congr (fun e => ?_)
  rw [FL_odd, neg_neg]

lemma qL_integral : ∫ e, qL e = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto FL_hasDeriv qL_integrable FL_bot FL_top]; ring

/-- `cosh (u + v) ≤ cosh u * exp |v|` -/
lemma cosh_add_le (u v : ℝ) : cosh (u + v) ≤ cosh u * exp |v| := by
  rw [cosh_add]
  have hs : |sinh u| ≤ cosh u := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (x := -u); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  have h1 : cosh v + |sinh v| = exp |v| := by
    rw [abs_sinh, ← cosh_abs]; exact cosh_add_sinh _
  have h2 : sinh u * sinh v ≤ cosh u * |sinh v| := by
    calc sinh u * sinh v ≤ |sinh u * sinh v| := le_abs_self _
      _ = |sinh u| * |sinh v| := abs_mul _ _
      _ ≤ cosh u * |sinh v| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hc := cosh_pos u
  nlinarith [h1]

/-- likelihood-ratio bound: `qL b * exp (-|a - b|) ≤ qL a`. -/
lemma qL_ratio (a b : ℝ) : qL b * exp (-|a - b|) ≤ qL a := by
  have h := cosh_add_le (b / 2) ((a - b) / 2)
  rw [show b / 2 + (a - b) / 2 = a / 2 by ring] at h
  have ha := cosh_pos (a / 2)
  have hb := cosh_pos (b / 2)
  have he : exp |(a - b) / 2| ^ 2 = exp |a - b| := by
    rw [← exp_nat_mul, abs_div, abs_two]; push_cast; ring_nf
  have hsq : cosh (a / 2) ^ 2 ≤ cosh (b / 2) ^ 2 * exp |a - b| := by
    rw [← he, ← mul_pow]; exact pow_le_pow_left₀ ha.le h 2
  have hE := exp_pos |a - b|
  unfold qL
  calc 1 / (4 * cosh (b / 2) ^ 2) * exp (-|a - b|) =
        1 / (4 * (cosh (b / 2) ^ 2 * exp |a - b|)) := by rw [exp_neg]; field_simp
    _ ≤ 1 / (4 * cosh (a / 2) ^ 2) := one_div_le_one_div_of_le (den_pos a) (by linarith)

/-- monotone likelihood ratio (log-concavity): for `u1 ≤ u2`, `d ≥ 0`,
`qL (u2 + d) * qL u1 ≤ qL (u1 + d) * qL u2`. -/
lemma qL_mlr {u1 u2 d : ℝ} (hu : u1 ≤ u2) (hd : 0 ≤ d) :
    qL (u2 + d) * qL u1 ≤ qL (u1 + d) * qL u2 := by
  have key : cosh ((u1 + d) / 2) * cosh (u2 / 2) ≤ cosh ((u2 + d) / 2) * cosh (u1 / 2) := by
    have e1 : cosh ((u1 + d) / 2) * cosh (u2 / 2) =
        (cosh ((u1 + d + u2) / 2) + cosh ((u1 + d - u2) / 2)) / 2 := by
      rw [show (u1 + d + u2) / 2 = (u1 + d) / 2 + u2 / 2 by ring,
        show (u1 + d - u2) / 2 = (u1 + d) / 2 + -(u2 / 2) by ring, cosh_add, cosh_add,
        cosh_neg, sinh_neg]; ring
    have e2 : cosh ((u2 + d) / 2) * cosh (u1 / 2) =
        (cosh ((u1 + d + u2) / 2) + cosh ((u2 + d - u1) / 2)) / 2 := by
      rw [show (u1 + d + u2) / 2 = (u2 + d) / 2 + u1 / 2 by ring,
        show (u2 + d - u1) / 2 = (u2 + d) / 2 + -(u1 / 2) by ring, cosh_add, cosh_add,
        cosh_neg, sinh_neg]; ring
    rw [e1, e2]
    have : cosh ((u1 + d - u2) / 2) ≤ cosh ((u2 + d - u1) / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg (by linarith : (0:ℝ) ≤ (u2 + d - u1) / 2), abs_le]
      constructor <;> linarith
    linarith
  have h1 := cosh_pos ((u1 + d) / 2)
  have h2 := cosh_pos (u2 / 2)
  have h3 := cosh_pos ((u2 + d) / 2)
  have h4 := cosh_pos (u1 / 2)
  have ksq : (cosh ((u1 + d) / 2) * cosh (u2 / 2)) ^ 2 ≤
      (cosh ((u2 + d) / 2) * cosh (u1 / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) key 2
  unfold qL
  rw [div_mul_div_comm, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [ksq]

end

end ReputationExit.CX



namespace ReputationExit.CX

open MeasureTheory Set Filter Topology

/-- **Monotone likelihood ratio implies first-order dominance.** If `w1/w0` is nondecreasing
(cross-multiplied form) and both densities have the same total mass, then a bounded nonincreasing
function has a smaller `w1`-integral than `w0`-integral. -/
theorem mlr_fosd (w0 w1 g : ℝ → ℝ) (hw0 : ∀ θ, 0 < w0 θ)
    (hi0 : Integrable w0) (hi1 : Integrable w1) (heq : ∫ θ, w1 θ = ∫ θ, w0 θ)
    (hmlr : ∀ θ θ', θ ≤ θ' → w1 θ * w0 θ' ≤ w1 θ' * w0 θ)
    (hg : Antitone g) (hgm : Measurable g) {M : ℝ} (hM : ∀ θ, |g θ| ≤ M) :
    ∫ θ, w1 θ * g θ ≤ ∫ θ, w0 θ * g θ := by
  set S := {θ | w0 θ ≤ w1 θ} with hSdef
  have hup : ∀ θ θ', θ ∈ S → θ ≤ θ' → θ' ∈ S := by
    intro θ θ' hθ hle
    have h := hmlr θ θ' hle
    have hθ' : w0 θ ≤ w1 θ := hθ
    show w0 θ' ≤ w1 θ'
    have h1 : w0 θ * w0 θ' ≤ w1 θ * w0 θ' := mul_le_mul_of_nonneg_right hθ' (hw0 θ').le
    have h2 : w0 θ' * w0 θ ≤ w1 θ' * w0 θ := by linarith
    exact le_of_mul_le_mul_right h2 (hw0 θ)
  -- a constant `g0` with `(w1 - w0) * g ≤ (w1 - w0) * g0` pointwise
  have hkey : ∃ g0 : ℝ, ∀ θ, (w1 θ - w0 θ) * g θ ≤ (w1 θ - w0 θ) * g0 := by
    by_cases hne : S.Nonempty
    · by_cases hb : BddBelow S
      · refine ⟨g (sInf S), fun θ => ?_⟩
        rcases lt_trichotomy θ (sInf S) with h | h | h
        · have hn : θ ∉ S := fun hm => absurd (csInf_le hb hm) (not_le.2 h)
          have hlt : w1 θ < w0 θ := lt_of_not_ge hn
          have := hg h.le
          nlinarith
        · rw [h]
        · obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne h
          have hm : θ ∈ S := hup s θ hs hslt.le
          have hge : w0 θ ≤ w1 θ := hm
          have := hg h.le
          nlinarith
      · refine ⟨M, fun θ => ?_⟩
        have hm : θ ∈ S := by
          rw [not_bddBelow_iff] at hb
          obtain ⟨s, hs, hslt⟩ := hb θ
          exact hup s θ hs hslt.le
        have hge : w0 θ ≤ w1 θ := hm
        have := (abs_le.1 (hM θ)).2
        nlinarith
    · refine ⟨-M, fun θ => ?_⟩
      have hn : θ ∉ S := fun hm => hne ⟨θ, hm⟩
      have hlt : w1 θ < w0 θ := lt_of_not_ge hn
      have := (abs_le.1 (hM θ)).1
      nlinarith
  obtain ⟨g0, hg0⟩ := hkey
  have hbd : ∀ᵐ θ ∂volume, ‖g θ‖ ≤ M := Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs]; exact hM θ)
  have i1 : Integrable (fun θ => w1 θ * g θ) := hi1.mul_bdd hgm.aestronglyMeasurable hbd
  have i0 : Integrable (fun θ => w0 θ * g θ) := hi0.mul_bdd hgm.aestronglyMeasurable hbd
  have hd : Integrable (fun θ => (w1 θ - w0 θ) * g θ) := by
    have := i1.sub i0
    refine this.congr (Eventually.of_forall fun θ => ?_); simp only [Pi.sub_apply]; ring
  have hd0 : Integrable (fun θ => (w1 θ - w0 θ) * g0) := (hi1.sub hi0).mul_const g0
  have h1 : ∫ θ, (w1 θ - w0 θ) * g θ ≤ ∫ θ, (w1 θ - w0 θ) * g0 :=
    integral_mono hd hd0 hg0
  have h2 : ∫ θ, (w1 θ - w0 θ) * g0 = 0 := by
    rw [integral_mul_const, integral_sub hi1 hi0, heq, sub_self, zero_mul]
  have h3 : ∫ θ, (w1 θ - w0 θ) * g θ = (∫ θ, w1 θ * g θ) - ∫ θ, w0 θ * g θ := by
    calc ∫ θ, (w1 θ - w0 θ) * g θ = ∫ θ, (w1 θ * g θ - w0 θ * g θ) := by
          congr 1; ext θ; ring
      _ = _ := integral_sub i1 i0
  linarith

end ReputationExit.CX



namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real ProbabilityTheory

noncomputable section

/-- The standard Gaussian prior centred at `1/2`. -/
def pG (θ : ℝ) : ℝ := gaussianPDFReal (1 / 2) 1 θ

lemma pG_pos (θ : ℝ) : 0 < pG θ := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pG_int : Integrable pG := integrable_gaussianPDFReal _ _

lemma pG_one : ∫ θ, pG θ = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero

lemma pG_eq (θ : ℝ) : pG θ = (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
    exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := rfl

lemma pG_cont : Continuous pG := by
  have : pG = fun θ => (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
      exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := funext pG_eq
  rw [this]; fun_prop

lemma pG_diff : Differentiable ℝ pG := by
  have : pG = fun θ => (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
      exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := funext pG_eq
  rw [this]; fun_prop

lemma pG_le (θ : ℝ) : pG θ ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by
  rw [pG_eq]
  have h0 : 0 ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  have h1 : exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [exp_le_one_iff]; push_cast
    have := sq_nonneg (θ - 1 / 2); linarith
  calc _ ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

lemma pG_symm (x : ℝ) : pG (1 / 2 + x) = pG (1 / 2 - x) := by
  rw [pG_eq, pG_eq]; congr 2; ring

lemma pG_exp (b : ℝ) : Integrable (fun θ => pG θ * exp (b * θ)) := by
  have h := integrable_exp_mul_gaussianReal (μ := 1 / 2) (v := 1) b
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Eventually.of_forall fun θ => ?_)
  simp only [gaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]; rfl

end

end ReputationExit.CX



namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The counterexample game: Gaussian prior `N(1/2,1)`, logistic noise. -/
def G0 : RegimeGame := ⟨1, one_pos, fun c => 2 * c, 1 / 2, pG, qL⟩

variable {ς : ℝ}

lemma qs_cont (ς x : ℝ) : Continuous (fun θ : ℝ => qL ((x - θ) / ς)) :=
  qL_cont.comp ((continuous_const.sub continuous_id).div_const ς)

lemma pw_eq (x θ : ℝ) : G0.postWeight ς x θ = pG θ * qL ((x - θ) / ς) := rfl

lemma pw_pos (x θ : ℝ) : 0 < G0.postWeight ς x θ := by
  rw [pw_eq]; exact mul_pos (pG_pos θ) (qL_pos _)

lemma pw_int (x : ℝ) : Integrable (G0.postWeight ς x) := by
  have : Integrable (fun θ => pG θ * qL ((x - θ) / ς)) :=
    pG_int.mul_bdd (qs_cont ς x).aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (qL_pos _)]; exact qL_le _)
  exact this

lemma pw_cont (x : ℝ) : Continuous (G0.postWeight ς x) := by
  have : Continuous (fun θ => pG θ * qL ((x - θ) / ς)) := pG_cont.mul (qs_cont ς x)
  exact this

lemma Z_pos (x : ℝ) : 0 < ∫ t, G0.postWeight ς x t := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (pw_pos x θ).le) (pw_int x)]
  have : Function.support (G0.postWeight ς x) = univ := by
    ext θ; simp [(pw_pos (ς := ς) x θ).ne']
  rw [this]; simp

lemma post_pos (x θ : ℝ) : 0 < G0.postDensity ς x θ :=
  div_pos (pw_pos x θ) (Z_pos x)

lemma post_int (x : ℝ) : Integrable (G0.postDensity ς x) :=
  (pw_int x).div_const _

lemma post_one (x : ℝ) : ∫ θ, G0.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]; exact div_self (Z_pos x).ne'

lemma post_cont (x : ℝ) : Continuous (G0.postDensity ς x) :=
  (pw_cont x).div_const _

lemma post_diff (x : ℝ) : Differentiable ℝ (G0.postDensity ς x) := by
  have h : Differentiable ℝ (fun θ => pG θ * qL ((x - θ) / ς)) :=
    pG_diff.mul (qL_diff.comp ((differentiable_const _ |>.sub differentiable_id).div_const ς))
  exact h.div_const _

/-- the monotone likelihood ratio of posteriors -/
lemma post_mlr {x x' : ℝ} (hς : 0 < ς) (hx : x ≤ x') (θ θ' : ℝ) (hθ : θ ≤ θ') :
    G0.postDensity ς x' θ * G0.postDensity ς x θ' ≤
      G0.postDensity ς x' θ' * G0.postDensity ς x θ := by
  have hu : (x - θ') / ς ≤ (x - θ) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  have hd : 0 ≤ (x' - x) / ς := div_nonneg (by linarith) hς.le
  have h := qL_mlr hu hd
  rw [show (x - θ) / ς + (x' - x) / ς = (x' - θ) / ς by ring,
    show (x - θ') / ς + (x' - x) / ς = (x' - θ') / ς by ring] at h
  unfold RegimeGame.postDensity
  rw [pw_eq, pw_eq, pw_eq, pw_eq]
  set Z1 := ∫ t, G0.postWeight ς x' t
  set Z0 := ∫ t, G0.postWeight ς x t
  have hK : 0 ≤ pG θ * pG θ' / (Z1 * Z0) :=
    div_nonneg (mul_pos (pG_pos θ) (pG_pos θ')).le (mul_pos (Z_pos x') (Z_pos x)).le
  have e1 : pG θ * qL ((x' - θ) / ς) / Z1 * (pG θ' * qL ((x - θ') / ς) / Z0) =
      pG θ * pG θ' / (Z1 * Z0) * (qL ((x' - θ) / ς) * qL ((x - θ') / ς)) := by ring
  have e2 : pG θ' * qL ((x' - θ') / ς) / Z1 * (pG θ * qL ((x - θ) / ς) / Z0) =
      pG θ * pG θ' / (Z1 * Z0) * (qL ((x' - θ') / ς) * qL ((x - θ) / ς)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h hK

lemma setInt_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Iic a, f t = ∫ t, f t * (Iic a).indicator (fun _ => (1 : ℝ)) t := by
  rw [← integral_indicator measurableSet_Iic]
  congr 1; ext t
  by_cases h : t ∈ Iic a <;> simp [h]

lemma ind_anti (a : ℝ) : Antitone ((Iic a).indicator (fun _ => (1 : ℝ))) := by
  intro s t hst
  by_cases ht : t ∈ Iic a
  · have hs : s ∈ Iic a := le_trans hst ht
    simp [hs, ht]
  · by_cases hs : s ∈ Iic a <;> simp [hs, ht]

lemma condCdfTheta_anti (hς : 0 < ς) (θ0 : ℝ) :
    Antitone (fun x => G0.condCdfTheta ς x θ0) := by
  intro x x' hx
  show ∫ t in Iic θ0, G0.postDensity ς x' t ≤ ∫ t in Iic θ0, G0.postDensity ς x t
  rw [setInt_eq, setInt_eq]
  refine mlr_fosd (G0.postDensity ς x) (G0.postDensity ς x') _ (post_pos x) (post_int x)
    (post_int x') (by rw [post_one, post_one]) (post_mlr hς hx) (ind_anti θ0)
    (measurable_const.indicator measurableSet_Iic) (M := 1) (fun t => ?_)
  by_cases h : t ∈ Iic θ0 <;> simp [h]

end

end ReputationExit.CX



namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

variable {ς : ℝ}

lemma qsd_int (hς : 0 < ς) (θ : ℝ) : Integrable (fun t => qL ((t - θ) / ς) / ς) :=
  (((qL_integrable.comp_div hς.ne').comp_sub_right θ)).div_const ς

lemma K_int (x t : ℝ) :
    Integrable (fun θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) :=
  (post_int x).bdd_mul ((qs_cont ς t).div_const ς).aestronglyMeasurable
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (by rw [abs_of_pos (qL_pos _)]; exact qL_le _)
        (abs_nonneg _) |>.trans (le_refl _))

lemma sd_pos (hς : 0 < ς) (x t : ℝ) : 0 < G0.secondDensity ς x t := by
  show 0 < ∫ θ, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ
  have hp : ∀ θ, 0 < qL ((t - θ) / ς) / ς * G0.postDensity ς x θ := fun θ =>
    mul_pos (div_pos (qL_pos _) hς) (post_pos x θ)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hp θ).le) (K_int x t)]
  have : Function.support (fun θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp θ).ne'
  rw [this]; simp

lemma sd_diff (hς : 0 < ς) (x : ℝ) : Differentiable ℝ (G0.secondDensity ς x) := by
  intro x0
  have hF' : ∀ x' θ, HasDerivAt (fun x' => qL ((x' - θ) / ς) / ς * G0.postDensity ς x θ)
      (qL' ((x' - θ) / ς) * (1 / ς) / ς * G0.postDensity ς x θ) x' := by
    intro x' θ
    have ha : HasDerivAt (fun x' : ℝ => (x' - θ) / ς) (1 / ς) x' := by
      simpa using ((hasDerivAt_id x').sub_const θ).div_const ς
    exact (((qL_hasDeriv _).comp x' ha).div_const ς).mul_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x0)
    (F := fun x' θ => qL ((x' - θ) / ς) / ς * G0.postDensity ς x θ)
    (F' := fun x' θ => qL' ((x' - θ) / ς) * (1 / ς) / ς * G0.postDensity ς x θ)
    (bound := fun θ => 1 / ς / ς * G0.postDensity ς x θ) univ_mem
    (Eventually.of_forall fun x' => (K_int x x').aestronglyMeasurable) (K_int x x0)
    ?_ ?_ ((post_int x).const_mul _) (Eventually.of_forall fun θ x' _ => hF' x' θ)
  · exact h.2.differentiableAt
  · have hc : Continuous (fun θ => qL' ((x0 - θ) / ς)) := by
      unfold qL'
      have : Continuous (fun θ : ℝ => (x0 - θ) / ς / 2) :=
        ((continuous_const.sub continuous_id).div_const ς).div_const 2
      refine Continuous.div (by fun_prop) (by fun_prop) (fun θ => ?_)
      have := den_pos ((x0 - θ) / ς); positivity
    exact ((hc.mul_const _).div_const _ |>.mul (post_cont x)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x' _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (post_pos x θ), abs_div, abs_mul,
      abs_of_pos (show (0:ℝ) < 1 / ς by positivity), abs_of_pos hς]
    have h1 := qL'_abs_le ((x' - θ) / ς)
    have hp := (post_pos (ς := ς) x θ).le
    have : |qL' ((x' - θ) / ς)| * (1 / ς) / ς ≤ 1 / ς / ς := by
      rw [div_le_div_iff_of_pos_right hς]
      exact mul_le_of_le_one_left (by positivity) h1
    exact mul_le_mul_of_nonneg_right this hp

lemma FL_mono : Monotone FL :=
  monotone_of_deriv_nonneg (fun e => (FL_hasDeriv e).differentiableAt)
    (fun e => by rw [(FL_hasDeriv e).deriv]; exact (qL_pos e).le)

lemma FL_cont : Continuous FL :=
  continuous_iff_continuousAt.2 fun e => (FL_hasDeriv e).continuousAt

lemma FL_abs (e : ℝ) : |FL e| ≤ 1 / 2 := by
  unfold FL
  have hc := cosh_pos (e / 2)
  have hs : |sinh (e / 2)| ≤ cosh (e / 2) := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (-(e / 2)); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * cosh (e / 2)), div_le_iff₀ (by positivity)]
  linarith

lemma inner_Iic (hς : 0 < ς) (a θ : ℝ) :
    ∫ t in Iic a, qL ((t - θ) / ς) / ς = FL ((a - θ) / ς) + 1 / 2 := by
  have ha : ∀ t, HasDerivAt (fun t : ℝ => (t - θ) / ς) (1 / ς) t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const θ).div_const ς
  have hd : ∀ t, HasDerivAt (fun t => FL ((t - θ) / ς)) (qL ((t - θ) / ς) / ς) t := fun t => by
    have h2 := (FL_hasDeriv ((t - θ) / ς)).comp t (ha t)
    rw [mul_one_div] at h2; exact h2
  have hlim : Tendsto (fun t : ℝ => (t - θ) / ς) atBot atBot := by
    have : Tendsto (fun t : ℝ => t - θ) atBot atBot := by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right _ (-θ) tendsto_id
    exact this.atBot_div_const hς
  rw [integral_Iic_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) (qsd_int hς θ).integrableOn (FL_bot.comp hlim)]
  ring

lemma condCdfSignal_eq (hς : 0 < ς) (x a : ℝ) :
    G0.condCdfSignal ς x a = ∫ θ, G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := by
  show ∫ t in Iic a, (∫ θ, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) = _
  have hK : Continuous (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => qL ((p.1 - p.2) / ς)) :=
      qL_cont.comp ((continuous_fst.sub continuous_snd).div_const ς)
    exact (h1.div_const ς).mul ((post_cont x).comp continuous_snd)
  have hnn : ∀ t θ, 0 ≤ qL ((t - θ) / ς) / ς * G0.postDensity ς x θ := fun t θ =>
    mul_nonneg (div_pos (qL_pos _) hς).le (post_pos x θ).le
  have hin : ∀ θ, ∫ t in Iic a, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ =
      G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := fun θ => by
    rw [integral_mul_const, inner_Iic hς, mul_comm]
  have hg : Integrable (fun θ => G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2)) :=
    (post_int x).mul_bdd (c := 1) ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun θ => by
        have := abs_le.1 (FL_abs ((a - θ) / ς))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hint : Integrable (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ))
      ((volume.restrict (Iic a)).prod volume) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
    · have := ((qsd_int hς θ).mul_const (G0.postDensity ς x θ)).integrableOn (s := Iic a)
      exact this
    refine hg.congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hin θ]
    congr 1; ext t; rw [Real.norm_eq_abs, abs_of_nonneg (hnn t θ)]
  rw [integral_integral_swap hint]
  congr 1; ext θ; exact hin θ

lemma condCdfSignal_anti (hς : 0 < ς) (a : ℝ) :
    Antitone (fun x => G0.condCdfSignal ς x a) := by
  intro x x' hx
  show G0.condCdfSignal ς x' a ≤ G0.condCdfSignal ς x a
  rw [condCdfSignal_eq hς, condCdfSignal_eq hς]
  have hganti : Antitone (fun θ => FL ((a - θ) / ς) + 1 / 2) := by
    intro s t hst
    have : (a - t) / ς ≤ (a - s) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
    have := FL_mono this
    linarith
  refine mlr_fosd (G0.postDensity ς x) (G0.postDensity ς x') _ (post_pos x) (post_int x)
    (post_int x') (by rw [post_one, post_one]) (post_mlr hς hx) hganti
    ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).measurable (M := 1) (fun θ => ?_)
  have := abs_le.1 (FL_abs ((a - θ) / ς))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Assumption 3 holds for the Gaussian–logistic game at every noise level.** -/
theorem G0_A3 (hς : 0 < ς) : G0.Assumption3 ς := by
  refine ⟨qL_cont, pG_cont, qL_pos, pG_pos, ⟨1 / 4, ?_⟩, ⟨(√(2 * π * ((1 : NNReal) : ℝ)))⁻¹, ?_⟩, qL_integrable, qL_integral,
    pG_int, pG_one, qL_symm, fun x => pG_symm x, by norm_num [G0], post_pos, post_diff,
    condCdfTheta_anti hς, sd_pos hς, sd_diff hς, condCdfSignal_anti hς⟩
  · rintro _ ⟨e, rfl⟩; exact qL_le e
  · rintro _ ⟨e, rfl⟩; exact pG_le e

end

end ReputationExit.CX



namespace ReputationExit.A3LAux

open MeasureTheory Set Filter Topology Real ReputationExit.CX

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

section
variable {G} (hq : G.q = qL) (hpos : ∀ θ, 0 < G.p θ) (hpc : Continuous G.p)
  (hpi : Integrable G.p) {B : ℝ} (hB : ∀ θ, G.p θ ≤ B)
include hq

lemma pw_eq (x θ : ℝ) : G.postWeight ς x θ = G.p θ * qL ((x - θ) / ς) := by
  show G.p θ * G.q ((x - θ) / ς) = _; rw [hq]

include hpos in
lemma pw_pos (x θ : ℝ) : 0 < G.postWeight ς x θ := by
  rw [pw_eq hq]; exact mul_pos (hpos θ) (qL_pos _)

include hpi in
lemma pw_int (x : ℝ) : Integrable (G.postWeight ς x) := by
  have : Integrable (fun θ => G.p θ * qL ((x - θ) / ς)) :=
    hpi.mul_bdd (qs_cont ς x).aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (qL_pos _)]; exact qL_le _)
  refine this.congr (Eventually.of_forall fun θ => ?_)
  rw [pw_eq hq]

include hpc in
lemma pw_cont (x : ℝ) : Continuous (G.postWeight ς x) := by
  have : Continuous (fun θ => G.p θ * qL ((x - θ) / ς)) := hpc.mul (qs_cont ς x)
  refine this.congr (fun θ => ?_)
  rw [pw_eq hq]

include hpos hpi in
lemma Z_pos (x : ℝ) : 0 < ∫ t, G.postWeight ς x t := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (pw_pos hq hpos x θ).le) (pw_int hq hpi x)]
  have : Function.support (G.postWeight ς x) = univ := by
    ext θ; simp [(pw_pos (ς := ς) hq hpos x θ).ne']
  rw [this]; simp

include hpos hpi in
lemma post_pos (x θ : ℝ) : 0 < G.postDensity ς x θ :=
  div_pos (pw_pos hq hpos x θ) (Z_pos hq hpos hpi x)

include hpi in
lemma post_int (x : ℝ) : Integrable (G.postDensity ς x) :=
  (pw_int hq hpi x).div_const _

include hpos hpi in
lemma post_one (x : ℝ) : ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]; exact div_self (Z_pos hq hpos hpi x).ne'

include hpc in
lemma post_cont (x : ℝ) : Continuous (G.postDensity ς x) :=
  (pw_cont hq hpc x).div_const _

lemma post_diff (hpd : Differentiable ℝ G.p) (x : ℝ) :
    Differentiable ℝ (G.postDensity ς x) := by
  have h : Differentiable ℝ (fun θ => G.p θ * qL ((x - θ) / ς)) :=
    hpd.mul (qL_diff.comp ((differentiable_const _ |>.sub differentiable_id).div_const ς))
  have e : G.postDensity ς x = fun θ => G.p θ * qL ((x - θ) / ς) / ∫ t, G.postWeight ς x t := by
    funext θ; unfold RegimeGame.postDensity; rw [pw_eq hq]
  rw [e]; exact h.div_const _

include hpos hpi in
lemma post_mlr {x x' : ℝ} (hς : 0 < ς) (hx : x ≤ x') (θ θ' : ℝ) (hθ : θ ≤ θ') :
    G.postDensity ς x' θ * G.postDensity ς x θ' ≤
      G.postDensity ς x' θ' * G.postDensity ς x θ := by
  have hu : (x - θ') / ς ≤ (x - θ) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  have hd : 0 ≤ (x' - x) / ς := div_nonneg (by linarith) hς.le
  have h := qL_mlr hu hd
  rw [show (x - θ) / ς + (x' - x) / ς = (x' - θ) / ς by ring,
    show (x - θ') / ς + (x' - x) / ς = (x' - θ') / ς by ring] at h
  unfold RegimeGame.postDensity
  rw [pw_eq hq, pw_eq hq, pw_eq hq, pw_eq hq]
  set Z1 := ∫ t, G.postWeight ς x' t
  set Z0 := ∫ t, G.postWeight ς x t
  have hK : 0 ≤ G.p θ * G.p θ' / (Z1 * Z0) :=
    div_nonneg (mul_pos (hpos θ) (hpos θ')).le
      (mul_pos (Z_pos hq hpos hpi x') (Z_pos hq hpos hpi x)).le
  have e1 : G.p θ * qL ((x' - θ) / ς) / Z1 * (G.p θ' * qL ((x - θ') / ς) / Z0) =
      G.p θ * G.p θ' / (Z1 * Z0) * (qL ((x' - θ) / ς) * qL ((x - θ') / ς)) := by ring
  have e2 : G.p θ' * qL ((x' - θ') / ς) / Z1 * (G.p θ * qL ((x - θ) / ς) / Z0) =
      G.p θ * G.p θ' / (Z1 * Z0) * (qL ((x' - θ') / ς) * qL ((x - θ) / ς)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h hK

include hpos hpi in
lemma condCdfTheta_anti (hς : 0 < ς) (θ0 : ℝ) :
    Antitone (fun x => G.condCdfTheta ς x θ0) := by
  intro x x' hx
  show ∫ t in Iic θ0, G.postDensity ς x' t ≤ ∫ t in Iic θ0, G.postDensity ς x t
  rw [setInt_eq, setInt_eq]
  refine mlr_fosd (G.postDensity ς x) (G.postDensity ς x') _ (post_pos hq hpos hpi x)
    (post_int hq hpi x) (post_int hq hpi x')
    (by rw [post_one hq hpos hpi, post_one hq hpos hpi]) (post_mlr hq hpos hpi hς hx)
    (ind_anti θ0) (measurable_const.indicator measurableSet_Iic) (M := 1) (fun t => ?_)
  by_cases h : t ∈ Iic θ0 <;> simp [h]

include hpi in
lemma K_int (x t : ℝ) :
    Integrable (fun θ => qL ((t - θ) / ς) / ς * G.postDensity ς x θ) :=
  (post_int hq hpi x).bdd_mul ((qs_cont ς t).div_const ς).aestronglyMeasurable
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (by rw [abs_of_pos (qL_pos _)]; exact qL_le _)
        (abs_nonneg _) |>.trans (le_refl _))

lemma sd_eq (x t : ℝ) : G.secondDensity ς x t =
    ∫ θ, qL ((t - θ) / ς) / ς * G.postDensity ς x θ := by
  show ∫ θ, G.q ((t - θ) / ς) / ς * G.postDensity ς x θ = _
  rw [hq]

include hpos hpi in
lemma sd_pos (hς : 0 < ς) (x t : ℝ) : 0 < G.secondDensity ς x t := by
  rw [sd_eq hq]
  have hp : ∀ θ, 0 < qL ((t - θ) / ς) / ς * G.postDensity ς x θ := fun θ =>
    mul_pos (div_pos (qL_pos _) hς) (post_pos hq hpos hpi x θ)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hp θ).le) (K_int hq hpi x t)]
  have : Function.support (fun θ => qL ((t - θ) / ς) / ς * G.postDensity ς x θ) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp θ).ne'
  rw [this]; simp

include hpos hpi hpc in
lemma sd_diff (hς : 0 < ς) (x : ℝ) : Differentiable ℝ (G.secondDensity ς x) := by
  have e : G.secondDensity ς x = fun t => ∫ θ, qL ((t - θ) / ς) / ς * G.postDensity ς x θ := by
    funext t; exact sd_eq hq x t
  rw [e]
  intro x0
  have hF' : ∀ x' θ, HasDerivAt (fun x' => qL ((x' - θ) / ς) / ς * G.postDensity ς x θ)
      (qL' ((x' - θ) / ς) * (1 / ς) / ς * G.postDensity ς x θ) x' := by
    intro x' θ
    have ha : HasDerivAt (fun x' : ℝ => (x' - θ) / ς) (1 / ς) x' := by
      simpa using ((hasDerivAt_id x').sub_const θ).div_const ς
    exact (((qL_hasDeriv _).comp x' ha).div_const ς).mul_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x0)
    (F := fun x' θ => qL ((x' - θ) / ς) / ς * G.postDensity ς x θ)
    (F' := fun x' θ => qL' ((x' - θ) / ς) * (1 / ς) / ς * G.postDensity ς x θ)
    (bound := fun θ => 1 / ς / ς * G.postDensity ς x θ) univ_mem
    (Eventually.of_forall fun x' => (K_int hq hpi x x').aestronglyMeasurable) (K_int hq hpi x x0)
    ?_ ?_ ((post_int hq hpi x).const_mul _) (Eventually.of_forall fun θ x' _ => hF' x' θ)
  · exact h.2.differentiableAt
  · have hc : Continuous (fun θ => qL' ((x0 - θ) / ς)) := by
      unfold qL'
      have : Continuous (fun θ : ℝ => (x0 - θ) / ς / 2) :=
        ((continuous_const.sub continuous_id).div_const ς).div_const 2
      refine Continuous.div (by fun_prop) (by fun_prop) (fun θ => ?_)
      have := den_pos ((x0 - θ) / ς); positivity
    exact ((hc.mul_const _).div_const _ |>.mul (post_cont hq hpc x)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x' _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (post_pos hq hpos hpi x θ), abs_div, abs_mul,
      abs_of_pos (show (0:ℝ) < 1 / ς by positivity), abs_of_pos hς]
    have h1 := qL'_abs_le ((x' - θ) / ς)
    have hp := (post_pos (ς := ς) hq hpos hpi x θ).le
    have : |qL' ((x' - θ) / ς)| * (1 / ς) / ς ≤ 1 / ς / ς := by
      rw [div_le_div_iff_of_pos_right hς]
      exact mul_le_of_le_one_left (by positivity) h1
    exact mul_le_mul_of_nonneg_right this hp

include hpos hpi hpc in
lemma condCdfSignal_eq (hς : 0 < ς) (x a : ℝ) :
    G.condCdfSignal ς x a = ∫ θ, G.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := by
  show ∫ t in Iic a, G.secondDensity ς x t = _
  have e : ∀ t, G.secondDensity ς x t = ∫ θ, qL ((t - θ) / ς) / ς * G.postDensity ς x θ :=
    fun t => sd_eq hq x t
  simp_rw [e]
  have hK : Continuous (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G.postDensity ς x θ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => qL ((p.1 - p.2) / ς)) :=
      qL_cont.comp ((continuous_fst.sub continuous_snd).div_const ς)
    exact (h1.div_const ς).mul ((post_cont hq hpc x).comp continuous_snd)
  have hnn : ∀ t θ, 0 ≤ qL ((t - θ) / ς) / ς * G.postDensity ς x θ := fun t θ =>
    mul_nonneg (div_pos (qL_pos _) hς).le (post_pos hq hpos hpi x θ).le
  have hin : ∀ θ, ∫ t in Iic a, qL ((t - θ) / ς) / ς * G.postDensity ς x θ =
      G.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := fun θ => by
    rw [integral_mul_const, inner_Iic hς, mul_comm]
  have hg : Integrable (fun θ => G.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2)) :=
    (post_int hq hpi x).mul_bdd (c := 1)
      ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun θ => by
        have := abs_le.1 (FL_abs ((a - θ) / ς))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hint : Integrable (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G.postDensity ς x θ))
      ((volume.restrict (Iic a)).prod volume) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
    · have := ((qsd_int hς θ).mul_const (G.postDensity ς x θ)).integrableOn (s := Iic a)
      exact this
    refine hg.congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hin θ]
    congr 1; ext t; rw [Real.norm_eq_abs, abs_of_nonneg (hnn t θ)]
  rw [integral_integral_swap hint]
  congr 1; ext θ; exact hin θ

include hpos hpi hpc in
lemma condCdfSignal_anti (hς : 0 < ς) (a : ℝ) :
    Antitone (fun x => G.condCdfSignal ς x a) := by
  intro x x' hx
  show G.condCdfSignal ς x' a ≤ G.condCdfSignal ς x a
  rw [condCdfSignal_eq hq hpos hpc hpi hς, condCdfSignal_eq hq hpos hpc hpi hς]
  have hganti : Antitone (fun θ => FL ((a - θ) / ς) + 1 / 2) := by
    intro s t hst
    have : (a - t) / ς ≤ (a - s) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
    have := FL_mono this
    linarith
  refine mlr_fosd (G.postDensity ς x) (G.postDensity ς x') _ (post_pos hq hpos hpi x)
    (post_int hq hpi x) (post_int hq hpi x')
    (by rw [post_one hq hpos hpi, post_one hq hpos hpi]) (post_mlr hq hpos hpi hς hx) hganti
    ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).measurable (M := 1) (fun θ => ?_)
  have := abs_le.1 (FL_abs ((a - θ) / ς))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

end

/-- **Assumption 3 with logistic noise.** -/
theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, p, fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩ : RegimeGame).Assumption3 ς ↔
      (Differentiable ℝ p ∧ (∀ θ, 0 < p θ) ∧ BddAbove (Set.range p) ∧ Integrable p ∧
        ∫ θ, p θ = 1 ∧ (∀ x, p (mu + x) = p (mu - x)) ∧ mu ∈ Set.Ioo (0 : ℝ) 1) := by
  set G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩
    with hGdef
  have hq : G.q = qL := rfl
  constructor
  · intro hA
    have hd := (assumption_3_prior_differentiable G hς hA (by rw [hq]; exact qL_diff)).1
    obtain ⟨-, -, -, hpos, -, hbdd, -, -, hint, hone, -, hsym, hmu, -⟩ := hA
    exact ⟨hd, hpos, hbdd, hint, hone, hsym, hmu⟩
  · rintro ⟨hpd, hpos, ⟨B, hB⟩, hpi, hone, hsym, hmu⟩
    have hpc : Continuous G.p := hpd.continuous
    have hpd' : Differentiable ℝ G.p := hpd
    have hpos' : ∀ θ, 0 < G.p θ := hpos
    have hpi' : Integrable G.p := hpi
    refine ⟨qL_cont, hpc, qL_pos, hpos', ⟨1 / 4, ?_⟩, ⟨B, hB⟩, qL_integrable, qL_integral,
      hpi', hone, qL_symm, hsym, hmu, post_pos hq hpos' hpi', post_diff hq hpd',
      condCdfTheta_anti hq hpos' hpi' hς, sd_pos hq hpos' hpi' hς,
      sd_diff hq hpos' hpc hpi' hς, condCdfSignal_anti hq hpos' hpc hpi' hς⟩
    rintro _ ⟨e, rfl⟩; exact qL_le e

end

end ReputationExit.A3LAux


open ReputationExit MeasureTheory Set in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, p, fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩ : RegimeGame).Assumption3 ς ↔
      (Differentiable ℝ p ∧ (∀ θ, 0 < p θ) ∧ BddAbove (Set.range p) ∧ Integrable p ∧
        ∫ θ, p θ = 1 ∧ (∀ x, p (mu + x) = p (mu - x)) ∧ mu ∈ Set.Ioo (0 : ℝ) 1) :=
  ReputationExit.A3LAux.main cmax hcmax kappa p mu ς hς
