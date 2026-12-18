-- Prove2me | solution 1 for InterferenceDecision.t42_aa_clt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:04.462194+00:00
-- url     : https://prove2.me/submissions/406de05e-a4a3-4c13-8546-0ea933d71024

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
import Theorems.hex_0b.hex_66.Thm_InterferenceDecision_conv_inLaw_of_charFun
import Theorems.hex_4f.hex_d2.Thm_InterferenceDecision_conv_inLaw_mul
import Theorems.hex_80.hex_42.Thm_InterferenceDecision_conv_inLaw_congr
import Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2
import Theorems.hex_93.hex_ab.Thm_InterferenceDecision_bern_charfn_bound

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace T42p
open InterferenceDecision

section generic
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_nonneg {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E : X → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

lemma probOf_mono {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E F : X → Prop)
    (h : ∀ x, E x → F x) : probOf w E ≤ probOf w F := by
  classical
  unfold probOf
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x
  · simp [hE, h x hE]
  · simp only [hE, if_false]; split_ifs <;> simp [hw x]

lemma probOf_or_le {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E F : X → Prop) :
    probOf w (fun x => E x ∨ F x) ≤ probOf w E + probOf w F := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF, hw x]

lemma probOf_le_sum {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E : X → Prop) :
    probOf w E ≤ ∑ x, w x := by
  classical
  unfold probOf
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> simp [hw x]

lemma probOf_false {X : Type*} [Fintype X] (w : X → ℝ) : probOf w (fun _ => False) = 0 := by
  classical
  simp [probOf]

/-- Two statistics that agree outside events of vanishing probability have the same limit in
probability. -/
lemma convInProb_congr (w : ∀ N, Ω N → ℝ) (hw : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c : ℝ)
    (B : ∀ N, Ω N → Prop) (hfg : ∀ N ω, ¬ B N ω → f N ω = g N ω)
    (hB : Tendsto (fun N => probOf (w N) (B N)) atTop (𝓝 0)) (hf : ConvInProb w f c) :
    ConvInProb w g c := by
  intro ε hε
  have h1 := hf ε hε
  have hsum : Tendsto (fun N => probOf (w N) (fun ω => ε < |f N ω - c|) + probOf (w N) (B N))
      atTop (𝓝 0) := by simpa using h1.add hB
  refine squeeze_zero (fun N => probOf_nonneg _ (hw N) _) (fun N => ?_) hsum
  refine le_trans (probOf_mono _ (hw N) _ (fun ω => ε < |f N ω - c| ∨ B N ω) ?_)
    (probOf_or_le _ (hw N) _ _)
  intro ω hω
  by_cases hb : B N ω
  · exact Or.inr hb
  · left; rwa [hfg N ω hb]

lemma convInProb_const (w : ∀ N, Ω N → ℝ) (d : ℕ → ℝ) (c : ℝ) (hd : Tendsto d atTop (𝓝 c)) :
    ConvInProb w (fun N _ => d N) c := by
  intro ε hε
  have : ∀ᶠ N in atTop, |d N - c| < ε := by
    have := (Metric.tendsto_atTop.1 hd) ε hε
    obtain ⟨N0, hN0⟩ := this
    exact eventually_atTop.2 ⟨N0, fun N hN => by simpa [Real.dist_eq] using hN0 N hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with N hN
  have : (fun _ : Ω N => ε < |d N - c|) = fun _ => False := by
    funext _; simp only [eq_iff_iff, iff_false, not_lt]; exact hN.le
  rw [this, probOf_false]

/-- Expectation of a bounded function continuous at the limit point converges. -/
lemma tendsto_sum_of_convInProb (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω)
    (hw1 : ∀ N, ∑ ω, w N ω = 1) (f : ∀ N, Ω N → ℝ) (c : ℝ) (G : ℝ → ℝ) (hG : ContinuousAt G c)
    (B : ℝ) (hB : ∀ x, |G x| ≤ B) (hf : ConvInProb w f c) :
    Tendsto (fun N => ∑ ω, w N ω * G (f N ω)) atTop (𝓝 (G c)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hG (ε / 2) (by positivity)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hp := hf (δ / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hp) (ε / (4 * B + 4)) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have hP := hN0 N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOf_nonneg _ (hw0 N) _)] at hP
  rw [Real.dist_eq]
  have hrw : ∑ ω, w N ω * G (f N ω) - G c = ∑ ω, w N ω * (G (f N ω) - G c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1 N, one_mul]
  rw [hrw]
  calc |∑ ω, w N ω * (G (f N ω) - G c)| ≤ ∑ ω, |w N ω * (G (f N ω) - G c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (w N ω * (ε / 2) + (if δ / 2 < |f N ω - c| then w N ω else 0) * (2 * B)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw0 N ω)]
        have hGG : |G (f N ω) - G c| ≤ 2 * B := by
          calc |G (f N ω) - G c| ≤ |G (f N ω)| + |G c| := abs_sub _ _
            _ ≤ 2 * B := by linarith [hB (f N ω), hB c]
        by_cases hc : δ / 2 < |f N ω - c|
        · rw [if_pos hc]
          nlinarith [hw0 N ω, mul_le_mul_of_nonneg_left hGG (hw0 N ω)]
        · rw [if_neg hc, zero_mul, add_zero]
          push Not at hc
          have : dist (f N ω) c < δ := by rw [Real.dist_eq]; linarith
          have h2 := hδG this
          rw [Real.dist_eq] at h2
          exact mul_le_mul_of_nonneg_left h2.le (hw0 N ω)
    _ = ε / 2 + probOf (w N) (fun ω => δ / 2 < |f N ω - c|) * (2 * B) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1 N, one_mul]
        rfl
    _ < ε := by
        have : probOf (w N) (fun ω => δ / 2 < |f N ω - c|) * (2 * B) ≤
            ε / (4 * B + 4) * (2 * B) := mul_le_mul_of_nonneg_right hP.le (by linarith)
        have h3 : ε / (4 * B + 4) * (2 * B) < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

lemma convInLaw_congr_eventually (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (μ : Measure ℝ)
    (hf : ConvInLaw w f μ) (hfg : ∀ᶠ N in atTop, ∀ ω, f N ω = g N ω) : ConvInLaw w g μ := by
  intro h
  refine (hf h).congr' ?_
  filter_upwards [hfg] with N hN
  simp only [hN]

end generic

/-! ## Bernoulli assignment moments -/

section bern
variable {N : ℕ}

lemma bern_sum_prod (a : ℝ) (f : Fin N → Bool → ℝ) :
    ∑ ζ : Fin N → Bool, bernWeight a ζ * ∏ i, f i (ζ i) = ∏ i, ∑ b, bernPmf a b * f i b := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [bernWeight, ← Finset.prod_mul_distrib]

lemma bernPmf_sum (a : ℝ) : ∑ b, bernPmf a b = 1 := by
  simp [Fintype.sum_bool, bernPmf]

lemma bern_sum_one (a : ℝ) : ∑ ζ : Fin N → Bool, bernWeight a ζ = 1 := by
  have := bern_sum_prod (N := N) a (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; simp [bernPmf]

lemma bernPmf_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) : 0 ≤ bernPmf a b := by
  cases b <;> simp [bernPmf] <;> linarith

lemma bernWeight_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ζ : Fin N → Bool) :
    0 ≤ bernWeight a ζ :=
  Finset.prod_nonneg fun i _ => bernPmf_nonneg a ha0 ha1 _

lemma bern_pair (a : ℝ) (g h : Bool → ℝ) (i j : Fin N) :
    ∑ ζ : Fin N → Bool, bernWeight a ζ * (g (ζ i) * h (ζ j)) =
      ∏ k, ∑ b, bernPmf a b * ((if k = i then g b else 1) * (if k = j then h b else 1)) := by
  rw [← bern_sum_prod]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  congr 1
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp

lemma bern_cross (a : ℝ) (i j : Fin N) :
    ∑ ζ : Fin N → Bool, bernWeight a ζ * ((zr (ζ i) - a) * (zr (ζ j) - a)) =
      if i = j then a * (1 - a) else 0 := by
  rw [bern_pair a (fun b => zr b - a) (fun b => zr b - a)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.prod_eq_single i]
    · simp [Fintype.sum_bool, bernPmf, zr]; ring
    · intro k _ hk; simp [hk, bernPmf]
    · simp
  · rw [if_neg hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij, Fintype.sum_bool, bernPmf, zr]; ring

lemma bern_second_moment (a : ℝ) (c : Fin N → ℝ) :
    ∑ ζ : Fin N → Bool, bernWeight a ζ * (∑ i, (zr (ζ i) - a) * c i) ^ 2 =
      a * (1 - a) * ∑ i, c i ^ 2 := by
  have : ∀ ζ : Fin N → Bool, bernWeight a ζ * (∑ i, (zr (ζ i) - a) * c i) ^ 2 =
      ∑ i, ∑ j, c i * c j * (bernWeight a ζ * ((zr (ζ i) - a) * (zr (ζ j) - a))) := by
    intro ζ
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [this]
  have hc : ∀ (F : (Fin N → Bool) → Fin N → Fin N → ℝ),
      ∑ ζ, ∑ i, ∑ j, F ζ i j = ∑ i, ∑ j, ∑ ζ, F ζ i j := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← Finset.mul_sum, bern_cross]
  revert i
  suffices h : ∀ i, ∑ j, c i * c j * (if i = j then a * (1 - a) else 0) = a * (1 - a) * c i ^ 2 by
    intro i _; exact h i
  intro i
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp; ring

/-- Chebyshev's inequality for the centered Bernoulli sum. -/
lemma bern_cheb (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 0 < N) (c : Fin N → ℝ)
    (hc : ∀ i, |c i| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    probOf (bernWeight a) (fun ζ => ε < |(∑ i, (zr (ζ i) - a) * c i) / N|) ≤
      a * (1 - a) / (N * ε ^ 2) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold probOf
  calc (∑ ζ, if ε < |(∑ i, (zr (ζ i) - a) * c i) / N| then bernWeight a ζ else 0)
      ≤ ∑ ζ, bernWeight a ζ * (∑ i, (zr (ζ i) - a) * c i) ^ 2 / (N ^ 2 * ε ^ 2) := by
        refine Finset.sum_le_sum fun ζ _ => ?_
        have hw := bernWeight_nonneg a ha0 ha1 ζ
        split_ifs with h
        · rw [abs_div, abs_of_pos hNr, lt_div_iff₀ hNr] at h
          have h2 : (ε * N) ^ 2 ≤ (∑ i, (zr (ζ i) - a) * c i) ^ 2 := by
            rw [← sq_abs (∑ i, (zr (ζ i) - a) * c i)]
            exact pow_le_pow_left₀ (by positivity) h.le 2
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h2 hw]
        · positivity
    _ = a * (1 - a) * (∑ i, c i ^ 2) / (N ^ 2 * ε ^ 2) := by
        rw [← Finset.sum_div, bern_second_moment]
    _ ≤ a * (1 - a) * N / (N ^ 2 * ε ^ 2) := by
        gcongr
        calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]; nlinarith [hc i, abs_nonneg (c i)]
          _ = N := by simp
    _ = a * (1 - a) / (N * ε ^ 2) := by field_simp

end bern

end T42p

namespace T42p
open InterferenceDecision

/-! ## Abstract A/A experiment: assignments independent of the observations -/

abbrev AAΩ (Γ : ℕ → Type*) (N : ℕ) := (Fin N → Bool) × Γ N

section aa
variable {Γ : ℕ → Type*} [∀ N, Fintype (Γ N)]

/-- The A/A law `Bernoulli(a)^{⊗N} ⊗ W_N`. -/
def wAA (a : ℝ) (W : ∀ N, Γ N → ℝ) (N : ℕ) (ω : AAΩ Γ N) : ℝ := bernWeight a ω.1 * W N ω.2

variable (a : ℝ) (W : ∀ N, Γ N → ℝ)

lemma wAA_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hW0 : ∀ N γ, 0 ≤ W N γ) (N : ℕ) (ω : AAΩ Γ N) :
    0 ≤ wAA a W N ω :=
  mul_nonneg (bernWeight_nonneg a ha0 ha1 _) (hW0 _ _)

lemma sum_wAA_mul (N : ℕ) (f : AAΩ Γ N → ℝ) :
    ∑ ω, wAA a W N ω * f ω = ∑ γ, W N γ * ∑ ζ, bernWeight a ζ * f (ζ, γ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [wAA]; ring

lemma sum_wAA_mul_c (N : ℕ) (f : AAΩ Γ N → ℂ) :
    ∑ ω, (wAA a W N ω : ℂ) * f ω = ∑ γ, (W N γ : ℂ) * ∑ ζ, (bernWeight a ζ : ℂ) * f (ζ, γ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [wAA, Complex.ofReal_mul]; ring

lemma wAA_sum_one (hW1 : ∀ N, ∑ γ, W N γ = 1) (N : ℕ) : ∑ ω, wAA a W N ω = 1 := by
  have := sum_wAA_mul a W N (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp only [bern_sum_one, mul_one]; exact hW1 N

lemma probOf_wAA (N : ℕ) (E : AAΩ Γ N → Prop) :
    probOf (wAA a W N) E = ∑ γ, W N γ * probOf (bernWeight a) (fun ζ => E (ζ, γ)) := by
  classical
  have h1 : probOf (wAA a W N) E = ∑ ω, wAA a W N ω * (if E ω then 1 else 0) := by
    unfold probOf; refine Finset.sum_congr rfl fun ω _ => ?_; split_ifs <;> simp
  rw [h1, sum_wAA_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 1
  unfold probOf; refine Finset.sum_congr rfl fun ζ _ => ?_; split_ifs <;> simp

lemma probOf_wAA_snd (hW1 : ∀ N, ∑ γ, W N γ = 1) (N : ℕ) (E : Γ N → Prop) :
    probOf (wAA a W N) (fun ω => E ω.2) = probOf (W N) E := by
  classical
  rw [probOf_wAA]
  unfold probOf
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases h : E γ
  · simp [h, bern_sum_one]
  · simp [h]

lemma convInProb_lift (hW1 : ∀ N, ∑ γ, W N γ = 1) (f : ∀ N, Γ N → ℝ) (c : ℝ)
    (hf : ConvInProb W f c) : ConvInProb (wAA a W) (fun N ω => f N ω.2) c := by
  intro ε hε
  have := hf ε hε
  refine this.congr' (Eventually.of_forall fun N => ?_)
  exact (probOf_wAA_snd a W hW1 N (fun γ => ε < |f N γ - c|)).symm

/-- Chebyshev over the assignments, conditionally on the observations. -/
lemma cheb_lift (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hW0 : ∀ N γ, 0 ≤ W N γ)
    (hW1 : ∀ N, ∑ γ, W N γ = 1)
    (c : ∀ N, Γ N → Fin N → ℝ) (L : ℝ) (hL : 0 < L) (hc : ∀ N γ i, |c N γ i| ≤ L) :
    ConvInProb (wAA a W) (fun N ω => (∑ i, (zr (ω.1 i) - a) * c N ω.2 i) / N) 0 := by
  intro ε hε
  have hbd : ∀ N, 0 < N → probOf (wAA a W N)
      (fun ω => ε < |(∑ i, (zr (ω.1 i) - a) * c N ω.2 i) / N - 0|) ≤
        a * (1 - a) / (N * (ε / L) ^ 2) := by
    intro N hN
    rw [probOf_wAA]
    calc ∑ γ, W N γ * probOf (bernWeight a)
          (fun ζ => ε < |(∑ i, (zr (ζ i) - a) * c N γ i) / N - 0|)
        ≤ ∑ γ, W N γ * (a * (1 - a) / (N * (ε / L) ^ 2)) := by
          refine Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left ?_ (hW0 N γ)
          have h := bern_cheb a ha0 ha1 hN (fun i => c N γ i / L)
            (fun i => by rw [abs_div, abs_of_pos hL, div_le_one hL]; exact hc N γ i)
            (ε / L) (by positivity)
          refine le_trans (le_of_eq ?_) h
          congr 1; funext ζ
          rw [sub_zero]
          have : (∑ i, (zr (ζ i) - a) * (c N γ i / L)) = (∑ i, (zr (ζ i) - a) * c N γ i) / L := by
            rw [Finset.sum_div]; congr 1; funext i; ring
          rw [this, show (∑ i, (zr (ζ i) - a) * c N γ i) / L / (N : ℝ) =
            (∑ i, (zr (ζ i) - a) * c N γ i) / N / L by ring, abs_div _ L, abs_of_pos hL,
            div_lt_div_iff_of_pos_right hL]
      _ = a * (1 - a) / (N * (ε / L) ^ 2) := by rw [← Finset.sum_mul, hW1 N, one_mul]
  have hlim : Tendsto (fun N : ℕ => a * (1 - a) / (N * (ε / L) ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => (a * (1 - a) / (ε / L) ^ 2) * (1 / (N : ℝ))) atTop
        (𝓝 ((a * (1 - a) / (ε / L) ^ 2) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun N => ?_)
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun N => probOf_nonneg _
    (wAA_nonneg a W ha0 ha1 hW0 N) _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN using hbd N hN

end aa

/-! ## Convergence-in-probability helpers -/

section cp
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma convInProb_congr_abs (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (c d : ℝ)
    (hf : ConvInProb w f c) (h : ∀ᶠ N in atTop, ∀ ω, |g N ω - d| = |f N ω - c|) :
    ConvInProb w g d := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with N hN
  simp only [hN]

lemma convInProb_nonneg_lim (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω)
    (hw1 : ∀ N, ∑ ω, w N ω = 1) (f : ∀ N, Ω N → ℝ) (c : ℝ) (hfn : ∀ N ω, 0 ≤ f N ω)
    (hf : ConvInProb w f c) : 0 ≤ c := by
  classical
  by_contra hc
  push Not at hc
  have h := hf (-c / 2) (by linarith)
  have : ∀ N, probOf (w N) (fun ω => -c / 2 < |f N ω - c|) = 1 := by
    intro N
    rw [← hw1 N]; unfold probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [if_pos (show -c / 2 < |f N ω - c| by
      rw [abs_of_pos (by linarith [hfn N ω])]; linarith [hfn N ω])]
  simp only [this] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

lemma cp2 (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c d : ℝ)
    (F : ℝ → ℝ → ℝ) (hF : ContinuousAt (Function.uncurry F) (c, d))
    (hf : ConvInProb w f c) (hg : ConvInProb w g d) (e : ℝ) (he : F c d = e) :
    ConvInProb w (fun N ω => F (f N ω) (g N ω)) e := by
  subst he; exact conv_inProb_comp2 w hw0 f g c d F hF hf hg

end cp

/-! ## Algebraic identities -/

lemma nTreat_eq {N : ℕ} (ζ : Fin N → Bool) : (nTreat ζ : ℝ) = ∑ i, zr (ζ i) := by
  unfold nTreat; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nCtrl_eq {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = ∑ i, (1 - zr (ζ i)) := by
  unfold nCtrl; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nCtrl_eq' {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = N - nTreat ζ := by
  rw [nCtrl_eq, nTreat_eq, Finset.sum_sub_distrib]; simp

lemma sum_wsq_expand {N : ℕ} (v Y : Fin N → ℝ) (c : ℝ) :
    ∑ i, v i * (Y i - c) ^ 2 = ∑ i, v i * Y i ^ 2 - 2 * c * ∑ i, v i * Y i + c ^ 2 * ∑ i, v i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma var_identity {N : ℕ} (hN : 0 < N) (Y : Fin N → ℝ) :
    (∑ i, (Y i - (∑ j, Y j) / N) ^ 2) / N = (∑ i, Y i ^ 2) / N - ((∑ i, Y i) / N) ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have := sum_wsq_expand (fun _ => (1 : ℝ)) Y ((∑ j, Y j) / N)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at this
  rw [this]; field_simp; ring

lemma vt (n m S1 S2 : ℝ) (hn : 0 < n) :
    n * ((S2 - 2 * (S1 / m) * S1 + (S1 / m) ^ 2 * m) / (m * (m - 1))) =
      ((S2 / n) / (m / n) - ((S1 / n) / (m / n)) ^ 2) / (m / n - 1 / n) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hm1 : m = 1
  · subst hm1; simp
  have h1 : m - 1 ≠ 0 := sub_ne_zero.2 hm1
  have h2 : m / n - 1 / n ≠ 0 := by
    rw [← sub_div]; exact div_ne_zero h1 hn.ne'
  field_simp
  ring

lemma nvar_alg (n n1 A A2 Bt B2 : ℝ) (hn : 0 < n) :
    n * ((A2 - 2 * (A / n1) * A + (A / n1) ^ 2 * n1) / (n1 * (n1 - 1)) +
      ((B2 - A2) - 2 * ((Bt - A) / (n - n1)) * (Bt - A) + ((Bt - A) / (n - n1)) ^ 2 * (n - n1)) /
        ((n - n1) * ((n - n1) - 1))) =
    ((A2 / n) / (n1 / n) - ((A / n) / (n1 / n)) ^ 2) / (n1 / n - 1 / n) +
      ((B2 / n - A2 / n) / (1 - n1 / n) - ((Bt / n - A / n) / (1 - n1 / n)) ^ 2) /
        ((1 - n1 / n) - 1 / n) := by
  rw [mul_add, vt n n1 A A2 hn, vt n (n - n1) (Bt - A) (B2 - A2) hn]
  have : (n - n1) / n = 1 - n1 / n := by field_simp
  rw [this]; ring

lemma gte_alg (n n1 A Bt a : ℝ) (hn : 0 < n) (h1 : 0 < n1) (h0 : 0 < n - n1) :
    Real.sqrt n * (A / n1 - (Bt - A) / (n - n1)) =
      ((A - Bt / n * n1 - a * Bt + a * n * (Bt / n)) / Real.sqrt n) *
        (1 / ((n1 / n) * (1 - n1 / n))) := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ n = r ^ 2 := ⟨Real.sqrt n, Real.sqrt_pos.2 hn,
    (Real.sq_sqrt hn.le).symm⟩
  rw [Real.sqrt_sq hr0.le]
  have h0' : r ^ 2 - n1 ≠ 0 := h0.ne'
  have h3 : 1 - n1 / r ^ 2 ≠ 0 := by
    rw [one_sub_div (by positivity)]; exact div_ne_zero h0' (by positivity)
  field_simp
  ring

/-! ## The abstract A/A central limit theorem -/

section main
variable {Γ : ℕ → Type*} [∀ N, Fintype (Γ N)]

lemma cont_div (c d : ℝ) (hd : d ≠ 0) :
    ContinuousAt (Function.uncurry fun x y : ℝ => x / y) (c, d) :=
  ContinuousAt.div continuousAt_fst continuousAt_snd hd

lemma cont_poly (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (c d : ℝ) :
    ContinuousAt (Function.uncurry F) (c, d) := hF.continuousAt

lemma abs_mean_le {N : ℕ} (Y : Fin N → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hY : ∀ i, |Y i| ≤ B) :
    |(∑ i, Y i) / N| ≤ B := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [hB0]
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ i, Y i| ≤ ∑ i, |Y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => hY i
    _ = B * N := by simp [mul_comm]

lemma clt_S (W : ∀ N, Γ N → ℝ) (hW0 : ∀ N γ, 0 ≤ W N γ) (hW1 : ∀ N, ∑ γ, W N γ = 1)
    (Y : ∀ N, Γ N → Fin N → ℝ) (B : ℝ) (hB0 : 0 < B) (hY : ∀ N γ i, |Y N γ i| ≤ B) (m s : ℝ)
    (hm : ConvInProb W (fun N γ => (∑ i, Y N γ i) / N) m)
    (hs : ConvInProb W (fun N γ => (∑ i, Y N γ i ^ 2) / N) s)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hV : 0 ≤ s - m ^ 2) :
    ConvInLaw (wAA a W)
      (fun N ω => (∑ i, (zr (ω.1 i) - a) * (Y N ω.2 i - (∑ j, Y N ω.2 j) / N)) / Real.sqrt N)
      (gaussianReal 0 (a * (1 - a) * (s - m ^ 2)).toNNReal) := by
  have hw0 := wAA_nonneg a W ha0.le ha1.le hW0
  have hw1 := wAA_sum_one a W hW1
  apply conv_inLaw_of_charFun _ _ hw0 hw1
  intro t
  set L := 2 * B with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨C, hC⟩ := bern_charfn_bound a ha0 ha1 (t * L)
  set G : ℝ → ℝ := fun q => Real.exp (-(t ^ 2 * (a * (1 - a)) * max q 0) / 2) with hGdef
  have hGc : Continuous G := by
    rw [hGdef]; exact Real.continuous_exp.comp (by fun_prop)
  have hGb : ∀ x, |G x| ≤ 1 := by
    intro x; rw [hGdef]; dsimp only
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ t ^ 2 * (a * (1 - a)) * max x 0 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg ha0.le (by linarith))) (le_max_right _ _)
    linarith
  set q : ∀ N, Γ N → ℝ := fun N γ => (∑ i, Y N γ i ^ 2) / N - ((∑ i, Y N γ i) / N) ^ 2 with hqdef
  have hq : ConvInProb W q (s - m ^ 2) :=
    cp2 W hW0 _ _ s m (fun x y => x - y ^ 2) (cont_poly _ (by fun_prop) _ _) hs hm _ rfl
  have hlimR : Tendsto (fun N => ∑ γ, W N γ * G (q N γ)) atTop (𝓝 (G (s - m ^ 2))) :=
    tendsto_sum_of_convInProb W hW0 hW1 q _ G hGc.continuousAt 1 hGb hq
  have key : ∀ N : ℕ, 0 < N →
      ‖∑ ω, (wAA a W N ω : ℂ) * Complex.exp (((t * ((∑ i, (zr (ω.1 i) - a) *
          (Y N ω.2 i - (∑ j, Y N ω.2 j) / N)) / Real.sqrt N) : ℝ) : ℂ) * Complex.I) -
        ((∑ γ, W N γ * G (q N γ) : ℝ) : ℂ)‖ ≤ C / Real.sqrt N := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sum_wAA_mul_c]
    have hcast : ((∑ γ, W N γ * G (q N γ) : ℝ) : ℂ) = ∑ γ, (W N γ : ℂ) * (G (q N γ) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ γ, ‖(W N γ : ℂ) * ∑ ζ, (bernWeight a ζ : ℂ) * Complex.exp (((t * ((∑ i,
            (zr (ζ i) - a) * (Y N γ i - (∑ j, Y N γ j) / N)) / Real.sqrt N) : ℝ) : ℂ) *
            Complex.I) - (W N γ : ℂ) * (G (q N γ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ γ, W N γ * (C / Real.sqrt N) := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 N γ)]
          refine mul_le_mul_of_nonneg_left ?_ (hW0 N γ)
          set Yb := (∑ j, Y N γ j) / N with hYb
          have hYb' : |Yb| ≤ B := abs_mean_le _ B hB0.le (hY N γ)
          have hc : ∀ i, |(Y N γ i - Yb) / L| ≤ 1 := by
            intro i
            rw [abs_div, abs_of_pos hL0, div_le_one hL0]
            calc |Y N γ i - Yb| ≤ |Y N γ i| + |Yb| := abs_sub _ _
              _ ≤ L := by rw [hL]; linarith [hY N γ i]
          have h := hC N hN (fun i => (Y N γ i - Yb) / L) hc
          have e1 : ∀ ζ : Fin N → Bool, (t * L * ((∑ i, (zr (ζ i) - a) * ((Y N γ i - Yb) / L)) /
              Real.sqrt N)) = t * ((∑ i, (zr (ζ i) - a) * (Y N γ i - Yb)) / Real.sqrt N) := by
            intro ζ
            have : (∑ i, (zr (ζ i) - a) * ((Y N γ i - Yb) / L)) =
                (∑ i, (zr (ζ i) - a) * (Y N γ i - Yb)) / L := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [this]; field_simp
          simp only [e1] at h
          have hqn : 0 ≤ q N γ := by
            rw [hqdef]; dsimp only; rw [← var_identity hN]; positivity
          have e2 : -(t * L) ^ 2 * (a * (1 - a)) * ((∑ i, ((Y N γ i - Yb) / L) ^ 2) / N) / 2 =
              -(t ^ 2 * (a * (1 - a)) * max (q N γ) 0) / 2 := by
            rw [max_eq_left hqn, hqdef]; dsimp only
            rw [← var_identity hN, ← hYb]
            have : (∑ i, ((Y N γ i - Yb) / L) ^ 2) = (∑ i, (Y N γ i - Yb) ^ 2) / L ^ 2 := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [this]; field_simp
          have e2' : -(t * L) ^ 2 * (a * (1 - a)) * ((∑ i, ((Y N γ i - Yb) / L) ^ 2) / N) / 2 =
              -((t * L) ^ 2 * (a * (1 - a)) * ((∑ i, ((Y N γ i - Yb) / L) ^ 2) / N)) / 2 := by ring
          rw [← e2', e2] at h
          have e3 : ((G (q N γ) : ℝ) : ℂ) =
              Complex.exp ((-(t ^ 2 * (a * (1 - a)) * max (q N γ) 0) / 2 : ℝ) : ℂ) := by
            rw [hGdef]; dsimp only; rw [Complex.ofReal_exp]
          rw [e3]; exact h
      _ = C / Real.sqrt N := by rw [← Finset.sum_mul, hW1 N, one_mul]
  have hchar : charFun (gaussianReal 0 (a * (1 - a) * (s - m ^ 2)).toNNReal) t =
      ((G (s - m ^ 2) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal, hGdef]; dsimp only
    rw [Complex.ofReal_exp, max_eq_left hV,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg ha0.le (by linarith)) hV)]
    congr 1
    push_cast; ring
  rw [hchar]
  have hsq : Tendsto (fun N : ℕ => C / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := squeeze_zero_norm' (by
    filter_upwards [eventually_gt_atTop 0] with N hN using key N hN) hsq
  have h2 : Tendsto (fun N => ((∑ γ, W N γ * G (q N γ) : ℝ) : ℂ)) atTop
      (𝓝 ((G (s - m ^ 2) : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hlimR
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' (Eventually.of_forall fun N => ?_)
  simp only [sub_add_cancel]

theorem aa_clt (W : ∀ N, Γ N → ℝ) (hW0 : ∀ N γ, 0 ≤ W N γ) (hW1 : ∀ N, ∑ γ, W N γ = 1)
    (Y : ∀ N, Γ N → Fin N → ℝ) (B : ℝ) (hB : ∀ N γ i, |Y N γ i| ≤ B) (m s : ℝ)
    (hm : ConvInProb W (fun N γ => (∑ i, Y N γ i) / N) m)
    (hs : ConvInProb W (fun N γ => (∑ i, Y N γ i ^ 2) / N) s)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ConvInLaw (wAA a W) (fun N ω => Real.sqrt N * gteHat ω.1 (Y N ω.2))
      (gaussianReal 0 ((s - m ^ 2) / (a * (1 - a))).toNNReal) ∧
    ConvInProb (wAA a W) (fun N ω => (N : ℝ) * varHat ω.1 (Y N ω.2)) ((s - m ^ 2) / (a * (1 - a))) ∧
    (0 < s - m ^ 2 → ConvInLaw (wAA a W) (fun N ω => tStat ω.1 (Y N ω.2)) (gaussianReal 0 1)) := by
  classical
  -- basic facts
  have hw0 := wAA_nonneg a W ha0.le ha1.le hW0
  have hw1 := wAA_sum_one a W hW1
  set B' := |B| + 1 with hB'
  have hB'0 : 0 < B' := by positivity
  have hY : ∀ N γ i, |Y N γ i| ≤ B' := fun N γ i => (hB N γ i).trans (by
    rw [hB']; linarith [le_abs_self B])
  have ha' : 0 < 1 - a := by linarith
  have hev1 : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  -- convergence of the assignment proportion
  have hu : ConvInProb (wAA a W) (fun N ω => (nTreat ω.1 : ℝ) / N) a := by
    have h := cheb_lift a W ha0.le ha1.le hW0 hW1 (fun _ _ _ => 1) 1 one_pos (by simp)
    refine convInProb_congr_abs _ _ _ _ _ h ?_
    filter_upwards [hev1] with N hN ω
    congr 1
    rw [nTreat_eq, sub_zero]
    simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- lifted observation averages
  have hmL := convInProb_lift a W hW1 _ m hm
  have hsL := convInProb_lift a W hW1 _ s hs
  have hα : ConvInProb (wAA a W) (fun N ω => (∑ i, zr (ω.1 i) * Y N ω.2 i) / N) (a * m) := by
    have h := cheb_lift a W ha0.le ha1.le hW0 hW1 (fun N γ i => Y N γ i) B' hB'0 hY
    have h2 := cp2 _ hw0 _ _ 0 m (fun x y => x + a * y) (cont_poly _ (by fun_prop) _ _) h hmL
      (a * m) (by ring)
    refine convInProb_congr_abs _ _ _ _ _ h2 (Eventually.of_forall fun N ω => ?_)
    congr 1; congr 1
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hα2 : ConvInProb (wAA a W) (fun N ω => (∑ i, zr (ω.1 i) * Y N ω.2 i ^ 2) / N) (a * s) := by
    have h := cheb_lift a W ha0.le ha1.le hW0 hW1 (fun N γ i => Y N γ i ^ 2) (B' ^ 2)
      (by positivity) (fun N γ i => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY N γ i) 2)
    have h2 := cp2 _ hw0 _ _ 0 s (fun x y => x + a * y) (cont_poly _ (by fun_prop) _ _) h hsL
      (a * s) (by ring)
    refine convInProb_congr_abs _ _ _ _ _ h2 (Eventually.of_forall fun N ω => ?_)
    congr 1; congr 1
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  -- empirical variance
  have hq : ConvInProb W (fun N γ => (∑ i, Y N γ i ^ 2) / N - ((∑ i, Y N γ i) / N) ^ 2)
      (s - m ^ 2) :=
    cp2 W hW0 _ _ s m (fun x y => x - y ^ 2) (cont_poly _ (by fun_prop) _ _) hs hm _ rfl
  have hqnn : ∀ N γ, 0 ≤ (∑ i, Y N γ i ^ 2) / N - ((∑ i, Y N γ i) / N) ^ 2 := by
    intro N γ
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [← var_identity h]; positivity
  have hV : 0 ≤ s - m ^ 2 := convInProb_nonneg_lim W hW0 hW1 _ _ hqnn hq
  have hS := clt_S W hW0 hW1 Y B' hB'0 hY m s hm hs a ha0 ha1 hV
  have haa : a * (1 - a) ≠ 0 := mul_ne_zero ha0.ne' ha'.ne'
  have hR : ConvInProb (wAA a W)
      (fun N ω => 1 / (((nTreat ω.1 : ℝ) / N) * (1 - (nTreat ω.1 : ℝ) / N))) (1 / (a * (1 - a))) :=
    cp2 _ hw0 _ _ a a (fun x _ => 1 / (x * (1 - x)))
      (by
        show ContinuousAt (fun p : ℝ × ℝ => 1 / (p.1 * (1 - p.1))) (a, a)
        exact ContinuousAt.div continuousAt_const (by fun_prop) (by dsimp only; exact haa))
      hu hu _ rfl
  have hSR := conv_inLaw_mul _ _ _ hw0 hw1 _ _ hS hR
  have hmap : (gaussianReal 0 (a * (1 - a) * (s - m ^ 2)).toNNReal).map
      (fun x => x * (1 / (a * (1 - a)))) = gaussianReal 0 ((s - m ^ 2) / (a * (1 - a))).toNNReal := by
    rw [gaussianReal_map_mul_const]
    congr 1
    · simp
    · ext
      have h1 : 0 ≤ a * (1 - a) * (s - m ^ 2) := mul_nonneg (mul_nonneg ha0.le ha'.le) hV
      have h2 : 0 ≤ (s - m ^ 2) / (a * (1 - a)) := div_nonneg hV (mul_nonneg ha0.le ha'.le)
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
      field_simp
  rw [hmap] at hSR
  have hbad : Tendsto (fun N => probOf (wAA a W N) (fun ω => nTreat ω.1 = 0 ∨ nCtrl ω.1 = 0))
      atTop (𝓝 0) := by
    have hmin : 0 < min a (1 - a) := lt_min ha0 ha'
    have h := hu (min a (1 - a) / 2) (by positivity)
    refine squeeze_zero (fun N => probOf_nonneg _ (hw0 N) _)
      (fun N => probOf_mono _ (hw0 N) _ _ ?_) h
    intro ω hω
    dsimp only
    have hma : min a (1 - a) / 2 < a := by linarith [min_le_left a (1 - a)]
    have hmb : min a (1 - a) / 2 < 1 - a := by linarith [min_le_right a (1 - a)]
    rcases hω with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos ha0]; exact hma
    · have hn : (nTreat ω.1 : ℝ) = N := by
        have := nCtrl_eq' ω.1; rw [h0] at this; push_cast at this; linarith
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; rw [hn]; simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos ha0]
        exact hma
      · rw [hn, div_self (by positivity), abs_of_pos ha']; exact hmb
  have hU : ConvInLaw (wAA a W) (fun N ω => Real.sqrt N * gteHat ω.1 (Y N ω.2))
      (gaussianReal 0 ((s - m ^ 2) / (a * (1 - a))).toNNReal) := by
    refine conv_inLaw_congr _ _ _ hw0 hw1 _ hSR ?_
    refine convInProb_congr _ hw0 (fun _ _ => 0) _ 0
      (fun N ω => nTreat ω.1 = 0 ∨ nCtrl ω.1 = 0) ?_ hbad
      (convInProb_const _ _ 0 tendsto_const_nhds)
    intro N ω hgood
    push Not at hgood
    obtain ⟨h1, h0⟩ := hgood
    have hn1 : (0 : ℝ) < nTreat ω.1 := by exact_mod_cast Nat.pos_of_ne_zero h1
    have hn0 : (0 : ℝ) < nCtrl ω.1 := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hc := nCtrl_eq' ω.1
    have hN : (0 : ℝ) < N := by linarith
    have e := gte_alg N (nTreat ω.1) (∑ i, zr (ω.1 i) * Y N ω.2 i) (∑ i, Y N ω.2 i) a hN hn1
      (by linarith)
    have s1 : ∑ i, (1 - zr (ω.1 i)) * Y N ω.2 i = (∑ i, Y N ω.2 i) - ∑ i, zr (ω.1 i) * Y N ω.2 i := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    have s2 : ∑ i, (zr (ω.1 i) - a) * (Y N ω.2 i - (∑ j, Y N ω.2 j) / N) =
        (∑ i, zr (ω.1 i) * Y N ω.2 i) - (∑ i, Y N ω.2 i) / N * nTreat ω.1 - a * ∑ i, Y N ω.2 i +
          a * N * ((∑ i, Y N ω.2 i) / N) := by
      rw [nTreat_eq]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [gteHat, ybar1, ybar0, s1, hc, e, s2]; ring
  have he : ConvInProb (wAA a W) (fun N _ => 1 / (N : ℝ)) 0 :=
    convInProb_const _ _ 0 tendsto_one_div_atTop_nhds_zero_nat
  have c1 := cp2 _ hw0 _ _ (a * s) a (fun x y => x / y) (cont_div _ _ ha0.ne') hα2 hu s
    (by field_simp)
  have c2 := cp2 _ hw0 _ _ (a * m) a (fun x y => x / y) (cont_div _ _ ha0.ne') hα hu m
    (by field_simp)
  have c3 := cp2 _ hw0 _ _ s m (fun x y => x - y ^ 2) (cont_poly _ (by fun_prop) _ _) c1 c2
    (s - m ^ 2) rfl
  have c4 := cp2 _ hw0 _ _ a 0 (fun x y => x - y) (cont_poly _ (by fun_prop) _ _) hu he a
    (by ring)
  have c5 := cp2 _ hw0 _ _ (s - m ^ 2) a (fun x y => x / y) (cont_div _ _ ha0.ne') c3 c4
    ((s - m ^ 2) / a) rfl
  have d1 := cp2 _ hw0 _ _ s (a * s) (fun x y => x - y) (cont_poly _ (by fun_prop) _ _) hsL hα2
    (s - a * s) rfl
  have d2 := cp2 _ hw0 _ _ a a (fun x _ => 1 - x) (cont_poly _ (by fun_prop) _ _) hu hu
    (1 - a) rfl
  have d3 := cp2 _ hw0 _ _ (s - a * s) (1 - a) (fun x y => x / y) (cont_div _ _ ha'.ne') d1 d2 s
    (by field_simp; try ring)
  have d4 := cp2 _ hw0 _ _ m (a * m) (fun x y => x - y) (cont_poly _ (by fun_prop) _ _) hmL hα
    (m - a * m) rfl
  have d5 := cp2 _ hw0 _ _ (m - a * m) (1 - a) (fun x y => x / y) (cont_div _ _ ha'.ne') d4 d2 m
    (by field_simp; try ring)
  have d6 := cp2 _ hw0 _ _ s m (fun x y => x - y ^ 2) (cont_poly _ (by fun_prop) _ _) d3 d5
    (s - m ^ 2) rfl
  have d7 := cp2 _ hw0 _ _ (1 - a) 0 (fun x y => x - y) (cont_poly _ (by fun_prop) _ _) d2 he
    (1 - a) (by ring)
  have d8 := cp2 _ hw0 _ _ (s - m ^ 2) (1 - a) (fun x y => x / y) (cont_div _ _ ha'.ne') d6 d7
    ((s - m ^ 2) / (1 - a)) rfl
  have f := cp2 _ hw0 _ _ ((s - m ^ 2) / a) ((s - m ^ 2) / (1 - a)) (fun x y => x + y)
    (cont_poly _ (by fun_prop) _ _) c5 d8 ((s - m ^ 2) / (a * (1 - a))) (by field_simp; try ring)
  have hVar : ConvInProb (wAA a W) (fun N ω => (N : ℝ) * varHat ω.1 (Y N ω.2))
      ((s - m ^ 2) / (a * (1 - a))) := by
    refine convInProb_congr_abs _ _ _ _ _ f ?_
    filter_upwards [hev1] with N hN ω
    congr 2
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have s1 : ∑ i, (1 - zr (ω.1 i)) * Y N ω.2 i = (∑ i, Y N ω.2 i) - ∑ i, zr (ω.1 i) * Y N ω.2 i := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    have s1' : ∑ i, (1 - zr (ω.1 i)) * Y N ω.2 i ^ 2 =
        (∑ i, Y N ω.2 i ^ 2) - ∑ i, zr (ω.1 i) * Y N ω.2 i ^ 2 := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    have s3 : ∑ i, (1 - zr (ω.1 i)) = (N : ℝ) - nTreat ω.1 := by rw [← nCtrl_eq, nCtrl_eq']
    rw [varHat, ybar1, ybar0, sum_wsq_expand, sum_wsq_expand, s1, s1', s3, ← nTreat_eq,
      nCtrl_eq']
    exact nvar_alg _ _ _ _ _ _ hNr
  refine ⟨hU, hVar, fun hpos => ?_⟩
  set σ2 := (s - m ^ 2) / (a * (1 - a)) with hσ2
  have hσ : 0 < σ2 := div_pos hpos (mul_pos ha0 ha')
  have hR2 := cp2 _ hw0 _ _ σ2 σ2 (fun x _ => 1 / Real.sqrt x)
    (by
      show ContinuousAt (fun p : ℝ × ℝ => 1 / Real.sqrt p.1) (σ2, σ2)
      exact ContinuousAt.div continuousAt_const (by fun_prop)
        (by dsimp only; exact (Real.sqrt_pos.2 hσ).ne'))
    hVar hVar _ rfl
  have hT0 := conv_inLaw_mul _ _ _ hw0 hw1 _ _ hU hR2
  have hmap2 : (gaussianReal 0 σ2.toNNReal).map (fun x => x * (1 / Real.sqrt σ2)) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_mul_const]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hσ.le, NNReal.coe_one]
      rw [div_pow, Real.sq_sqrt hσ.le]; field_simp
  rw [hmap2] at hT0
  refine convInLaw_congr_eventually _ _ _ _ hT0 ?_
  filter_upwards [hev1] with N hN ω
  rw [tStat, Real.sqrt_mul (Nat.cast_nonneg N)]
  have hNs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  by_cases hv : Real.sqrt (varHat ω.1 (Y N ω.2)) = 0
  · simp [hv]
  · field_simp

end main

end T42p

open InterferenceDecision

theorem solution {Γ : ℕ → Type*} [∀ N, Fintype (Γ N)] (W : ∀ N, Γ N → ℝ)
    (hW0 : ∀ N γ, 0 ≤ W N γ) (hW1 : ∀ N, ∑ γ, W N γ = 1)
    (Y : ∀ N, Γ N → Fin N → ℝ) (B : ℝ) (hB : ∀ N γ i, |Y N γ i| ≤ B) (m s : ℝ)
    (hm : ConvInProb W (fun N γ => (∑ i, Y N γ i) / N) m)
    (hs : ConvInProb W (fun N γ => (∑ i, Y N γ i ^ 2) / N) s)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ConvInLaw (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
        (fun N ω => Real.sqrt N * gteHat ω.1 (Y N ω.2))
        (gaussianReal 0 ((s - m ^ 2) / (a * (1 - a))).toNNReal) ∧
      ConvInProb (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
        (fun N ω => (N : ℝ) * varHat ω.1 (Y N ω.2)) ((s - m ^ 2) / (a * (1 - a))) ∧
      (0 < s - m ^ 2 →
        ConvInLaw (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
          (fun N ω => tStat ω.1 (Y N ω.2)) (gaussianReal 0 1)) :=
  T42p.aa_clt W hW0 hW1 Y B hB m s hm hs a ha0 ha1
