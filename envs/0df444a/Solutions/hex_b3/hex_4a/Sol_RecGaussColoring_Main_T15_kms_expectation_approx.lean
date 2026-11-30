-- Prove2me | solution 1 for RecGaussColoring.Main.T15.kms_expectation_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:51.415902+00:00
-- url     : https://prove2.me/submissions/e65390f3-1cbd-4a01-8143-aa0290b4af0a

import Theorems.hex_fb.hex_9c.Thm_RecGaussColoring_Main_T15K_lemma_1_3_robust
import Theorems.hex_24.hex_d2.Thm_RecGaussColoring_Main_T15K_lemma_2_8_robust
import Theorems.hex_d0.hex_34.Thm_RecGaussColoring_Main_lemma_3_1
import Theorems.hex_1b.hex_45.Thm_RecGaussColoring_Main_fact_2_3

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15KG
open RecGaussColoring.Main.T15K

lemma sqrt97_lt : Real.sqrt 97 < 13 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma cDagger_lt_half : cDagger < 1/2 := by
  unfold cDagger; linarith [sqrt97_lt]

lemma mu_pos (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) : 0 < mu c := by
  unfold mu
  have h97 : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
  have hc' : 12 * c + 7 < Real.sqrt 97 := by unfold cDagger at hcD; linarith
  have hq : 12 * c ^ 2 + 14 * c - 4 < 0 := by nlinarith
  have hX : 0 < (1 + c) / (1 + 4 * c) := by positivity
  have hsX : 0 < Real.sqrt ((1 + c) / (1 + 4 * c)) := Real.sqrt_pos.2 hX
  have hlt : Real.sqrt (5 + 3 * c) < 3 * Real.sqrt ((1 + c) / (1 + 4 * c)) := by
    rw [Real.sqrt_lt' (by positivity), mul_pow, Real.sq_sqrt hX.le]
    rw [show (3:ℝ)^2 * ((1 + c) / (1 + 4 * c)) = 9 * (1 + c) / (1 + 4 * c) by ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have : 0 < 3 * Real.sqrt ((1 + c) / (1 + 4 * c)) - Real.sqrt (5 + 3 * c) := by linarith
  positivity

lemma corrBound_sq (c : ℝ) (hc : 0 ≤ c) : corrBound c ^ 2 = (1 + 4 * c) / (4 * (1 + c)) := by
  unfold corrBound
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp; ring

lemma corrBound_nonneg (c : ℝ) : 0 ≤ corrBound c := by
  unfold corrBound; positivity

lemma corrBound_lt_one (c : ℝ) (hc : 0 ≤ c) : corrBound c < 1 := by
  have h := corrBound_sq c hc
  have h1 : corrBound c ^ 2 < 1 := by
    rw [h, div_lt_one (by positivity)]; linarith
  nlinarith [corrBound_nonneg c]

lemma half_le_corrBound (c : ℝ) (hc : 0 ≤ c) : 1/2 ≤ corrBound c := by
  have h := corrBound_sq c hc
  have h1 : (1/2:ℝ) ^ 2 ≤ corrBound c ^ 2 := by
    rw [h, le_div_iff₀ (by positivity)]; nlinarith
  nlinarith [corrBound_nonneg c]

lemma typeBound_sq (c : ℝ) (hc : 0 ≤ c) : typeBound c ^ 2 = c / (1 + c) := by
  unfold typeBound; rw [Real.sq_sqrt (by positivity)]

lemma nuZero_pos (c : ℝ) (hc : 0 < c) (hc2 : c < 1/2) : 0 < nuZero c := by
  unfold nuZero
  apply lt_min
  · have : Real.sqrt (c * (1 + 4 * c)) < Real.sqrt (1 + c) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have : 0 < Real.sqrt (1 + c) - Real.sqrt (c * (1 + 4 * c)) := by linarith
    positivity
  · have hX : 0 ≤ c * (5 + 3 * c) / (1 + c) := by positivity
    have : Real.sqrt 3 * Real.sqrt (c * (5 + 3 * c) / (1 + c)) < 3 := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by norm_num)]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith

/-- `A(a,y) ≥ 0` on the parameter region. -/
lemma transA_nonneg (c a y : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (ha : |a| ≤ corrBound c)
    (hy : y ∈ Set.Icc (-typeBound c) (typeBound c)) : 0 ≤ transA a y := by
  unfold transA
  set L := corrBound c
  have hL0 : 0 ≤ L := corrBound_nonneg c
  have hL1 : L < 1 := corrBound_lt_one c hc.le
  have hL2 := corrBound_sq c hc.le
  have hT2 := typeBound_sq c hc.le
  have hT0 : 0 ≤ typeBound c := by unfold typeBound; positivity
  have hy' : |y| ≤ typeBound c := abs_le.2 ⟨hy.1, hy.2⟩
  have ha2 : a ^ 2 ≤ L ^ 2 := by
    have := abs_nonneg a; nlinarith [sq_abs a]
  have h1 : Real.sqrt (1 - L ^ 2) ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt 3 * (L * typeBound c) ≤ Real.sqrt (1 - L ^ 2) := by
    have hprod : 0 ≤ L * typeBound c := by positivity
    rw [show Real.sqrt 3 * (L * typeBound c) = Real.sqrt (3 * (L * typeBound c) ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hprod]]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hL2, hT2]
    rw [show 1 - (1 + 4 * c) / (4 * (1 + c)) = 3 / (4 * (1 + c)) by field_simp; ring]
    rw [show 3 * ((1 + 4 * c) / (4 * (1 + c)) * (c / (1 + c))) =
      (3 / (4 * (1 + c))) * (c * (1 + 4 * c) / (1 + c)) by field_simp]
    have : c * (1 + 4 * c) / (1 + c) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have : 0 ≤ 3 / (4 * (1 + c)) := by positivity
    nlinarith
  have h3 : |a * y| ≤ L * typeBound c := by
    rw [abs_mul]; exact mul_le_mul ha hy' (abs_nonneg _) hL0
  have h4 : -(L * typeBound c) ≤ a * y := (abs_le.1 h3).1
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- The lower bound `λ_{new} ≥ ν₀(c) - τ` used in Case 2 of the proof of Theorem 1.5 (p. 21). -/
lemma nextLambda_ge (c a lam y τ : ℝ) (hc : 0 < c) (hc2 : c < 1/2)
    (ha : |a| ≤ corrBound c) (hlam : 0 ≤ lam ∧ lam ≤ Real.sqrt (5 + 3 * c))
    (hy : y ∈ Set.Icc (-typeBound c) (typeBound c)) (hb : |transB a y| ≤ corrBound c) :
    nuZero c - τ ≤ nextLambda c a lam y τ := by
  unfold nextLambda
  have hA := transA_nonneg c a y hc hc2 ha hy
  set b := transB a y
  have hb2 : b ^ 2 < 1 := by
    have := corrBound_lt_one c hc.le
    have := abs_nonneg b; nlinarith [sq_abs b]
  have hs : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs1 : Real.sqrt (1 - b ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hT2 := typeBound_sq c hc.le
  have hy2 : y ^ 2 ≤ c / (1 + c) := by
    have : |y| ≤ typeBound c := abs_le.2 ⟨hy.1, hy.2⟩
    rw [← hT2]; have := abs_nonneg y; nlinarith [sq_abs y]
  have hl2 : lam ^ 2 ≤ 5 + 3 * c := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 5 + 3 * c by positivity)
    nlinarith
  have hsq : Real.sqrt ((5 + 3 * c - lam ^ 2) * (c / (1 + c) - y ^ 2)) ≤
      Real.sqrt (c * (5 + 3 * c) / (1 + c)) := by
    apply Real.sqrt_le_sqrt
    rw [show c * (5 + 3 * c) / (1 + c) = (5 + 3 * c) * (c / (1 + c)) by ring]
    have : 0 ≤ c / (1 + c) := by positivity
    apply mul_le_mul (by nlinarith) (by nlinarith) (by linarith) (by positivity)
  have hP : nuZero c ≤ 3/2 - Real.sqrt 3 / 2 * Real.sqrt (c * (5 + 3 * c) / (1 + c)) :=
    min_le_right _ _
  have hν := nuZero_pos c hc hc2
  have hN : nuZero c ≤ lam * transA a y + 3/2 - Real.sqrt 3 / 2 *
      Real.sqrt ((5 + 3 * c - lam ^ 2) * (c / (1 + c) - y ^ 2)) := by
    have := mul_nonneg hlam.1 hA
    have hs3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith
  have : nuZero c ≤ (lam * transA a y + 3/2 - Real.sqrt 3 / 2 *
      Real.sqrt ((5 + 3 * c - lam ^ 2) * (c / (1 + c) - y ^ 2))) / Real.sqrt (1 - b ^ 2) := by
    rw [le_div_iff₀ hs]; nlinarith
  linarith

lemma phiTail_eq_real (s : ℝ) : PhiTail s = (gaussianReal 0 1).real (Set.Ici s) := by
  unfold PhiTail Cohen2019.Robust.Phi
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hae : (Set.Ioi s : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ici s := Ioi_ae_eq_Ici
  rw [← measureReal_congr hae, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    cdf_eq_real]

lemma gaussProb_ge_inner {d : ℕ} (x : Space d) (hx : ‖x‖ = 1) (s : ℝ) :
    gaussProb {g : Space d | s ≤ ⟪g, x⟫} = PhiTail s := by
  let L : StrongDual ℝ (Space d) := innerSL ℝ x
  have hmap : (stdGaussian (Space d)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm, hx]
  have hset : {g : Space d | s ≤ ⟪g, x⟫} = L ⁻¹' Set.Ici s := by
    ext g; simp [L, real_inner_comm]
  unfold gaussProb
  rw [hset, ← map_measureReal_apply L.continuous.measurable measurableSet_Ici, hmap,
    phiTail_eq_real]

lemma phiTail_antitone : Antitone PhiTail := by
  intro a b hab
  unfold PhiTail Cohen2019.Robust.Phi
  have := (cdf (gaussianReal 0 1)).mono hab
  linarith

lemma phiTail_pos (s : ℝ) : 0 < PhiTail s := by
  rcases le_or_gt s 1 with h | h
  · have h1 := (fact_2_3 1 one_pos).1
    have : 0 < (1:ℝ) / (1 + 1 ^ 2) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 ^ 2 / 2) := by
      positivity
    exact lt_of_lt_of_le this (h1.trans (phiTail_antitone h))
  · have h1 := (fact_2_3 s (by linarith)).1
    have : 0 < s / (1 + s ^ 2) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-s ^ 2 / 2) := by
      have : 0 < s := by linarith
      positivity
    linarith

/-- Union bound over a family of unit vectors. -/
lemma gaussProb_exists_le {d : ℕ} (X : Finset (Space d)) (hX : ∀ x ∈ X, ‖x‖ = 1) (s : ℝ) :
    gaussProb {g : Space d | ∃ x ∈ X, s ≤ ⟪g, x⟫} ≤ (X.card : ℝ) * PhiTail s := by
  have hset : {g : Space d | ∃ x ∈ X, s ≤ ⟪g, x⟫} = ⋃ x ∈ X, {g : Space d | s ≤ ⟪g, x⟫} := by
    ext g; simp
  unfold gaussProb
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have : ∀ x ∈ X, (stdGaussian (Space d)).real {g : Space d | s ≤ ⟪g, x⟫} = PhiTail s :=
    fun x hx => gaussProb_ge_inner x (hX x hx) s
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

lemma isCover_mono {d : ℕ} {X : Finset (Space d)} {s s' δ δ' : ℝ} (h : IsCover X s δ)
    (hs : s' ≤ s) (hδ : δ' ≤ δ) : IsCover X s' δ' := by
  unfold IsCover gaussProb at *
  refine hδ.trans (h.trans (measureReal_mono ?_))
  intro g ⟨x, hx, hg⟩; exact ⟨x, hx, hs.trans hg⟩

lemma norm_normalizedDirection {n d : ℕ} (v : Fin n → Space d) (i j : Fin n)
    (hi : ‖v i‖ = 1) (hj : ‖v j‖ = 1) (hij : |⟪v i, v j⟫| < 1) :
    ‖normalizedDirection v i j‖ = 1 := by
  unfold normalizedDirection
  set ρ := ⟪v i, v j⟫
  have hρ2 : ρ ^ 2 < 1 := by have := abs_nonneg ρ; nlinarith [sq_abs ρ]
  have hpos : 0 < 1 - ρ ^ 2 := by linarith
  have hn2 : ‖v j - ρ • v i‖ ^ 2 = 1 - ρ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, hi, hj, Real.norm_eq_abs, real_inner_comm]
    have : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
    rw [mul_pow, this]; ring
  have hn : ‖v j - ρ • v i‖ = Real.sqrt (1 - ρ ^ 2) := by
    rw [← hn2, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := Real.sqrt_pos.2 hpos
  field_simp

/-- The part of the standing assumptions of §2.2 used by the contradiction argument. -/
def BaseSetting (c : ℝ) (D : CertificateData) (t : ℕ → ℝ) : Prop :=
  Tendsto (fun k => (D.graph k).n) atTop atTop ∧
  ∀ᶠ k in atTop, (∀ i, ‖D.vectors k i‖ = 1) ∧
    PhiTail (t k) = ((D.graph k).n : ℝ)^(-1/(5+3*c)) ∧ 0 < t k


/-- The shape of Lemma 2.8's conclusion, for a fixed loss parameter `τ`. -/
def ExtensionStep (c : ℝ) (D : CertificateData) (t : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ (l : ℕ), 1 ≤ l → ∀ (S : (k : ℕ) → Finset (Fin (D.graph k).n)) (a lam : ℕ → ℝ),
    (∀ k, |a k| ≤ corrBound c) → (∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5+3*c)) →
    AsymptoticCertificate D t l S a lam →
    ∃ y : ℕ → ℝ, (∀ k, y k ∈ Set.Icc (-typeBound c) (typeBound c)) ∧
      ∃ Snew : (k : ℕ) → Finset (Fin (D.graph k).n),
        AsymptoticCertificate D t (l+1) Snew
          (fun k => transB (a k) (y k))
          (fun k => nextLambda c (a k) (lam k) (y k) τ)

lemma t_tendsto {c : ℝ} (hc : 0 < c) {D : CertificateData} {t : ℕ → ℝ}
    (hD : BaseSetting c D t) : Tendsto t atTop atTop := by
  rw [tendsto_atTop]
  intro T
  have h0 : Tendsto (fun k => (((D.graph k).n : ℕ) : ℝ) ^ (-1/(5+3*c))) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (show 0 < 1/(5+3*c) by positivity)
    rw [neg_div]
    exact this.comp (tendsto_natCast_atTop_atTop.comp hD.1)
  filter_upwards [h0.eventually (gt_mem_nhds (phiTail_pos T)), hD.2] with k hk hs
  by_contra hlt
  push Not at hlt
  have := phiTail_antitone hlt.le
  rw [hs.2.1] at this
  linarith

/-- Lowering the threshold parameter preserves an asymptotic certificate. -/
lemma cert_lower {c : ℝ} {D : CertificateData} {t : ℕ → ℝ} (hD : BaseSetting c D t)
    {l : ℕ} {S : (k : ℕ) → Finset (Fin (D.graph k).n)} {a lam lam' : ℕ → ℝ}
    (h : AsymptoticCertificate D t l S a lam) (hle : ∀ k, lam' k ≤ lam k) :
    AsymptoticCertificate D t l S a lam' := by
  obtain ⟨e, f, he, hf, ⟨h1, h2, h3⟩, hw⟩ := h
  refine ⟨e, f, he, hf, ⟨h1, h2, ?_⟩, hw⟩
  filter_upwards [h3, hD.2] with k hk hs
  refine ⟨hk.1, isCover_mono hk.2 ?_ le_rfl⟩
  have := hs.2.2
  have := mul_le_mul_of_nonneg_right (hle k) this.le
  linarith

lemma eventually_abs_le_of_smallO {e t : ℕ → ℝ} (he : SmallO e t) {r : ℝ} (hr : 0 < r)
    (ht : ∀ᶠ k in atTop, 0 < t k) : ∀ᶠ k in atTop, |e k| ≤ r * t k := by
  filter_upwards [he.eventually (Metric.ball_mem_nhds 0 hr), ht] with k hk htk
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htk, div_lt_iff₀ htk] at hk
  exact hk.le

lemma final_arith {σ δ T F Ln : ℝ} (hδ : 0 < δ) (hσ0 : 0 ≤ σ) (hT : 0 < T)
    (hlog : -F ≤ Ln + -((σ + 3 * δ / 4) * T) ^ 2 / 2) (hf1 : F ≤ δ ^ 2 / 64 * T ^ 2)
    (hlogn : Ln ≤ σ ^ 2 * (T ^ 2 / 2 + 6 * T)) (hT2 : 6 * σ ^ 2 ≤ δ ^ 2 / 64 * T) : False := by
  have hT3 : T * (6 * σ ^ 2) ≤ T * (δ ^ 2 / 64 * T) := mul_le_mul_of_nonneg_left hT2 hT.le
  have hT0 : 0 < T ^ 2 := by positivity
  have h1 : ((σ + 3 * δ / 4) * T) ^ 2 / 2 ≤ σ ^ 2 * T ^ 2 / 2 + 2 * (δ ^ 2 / 64) * T ^ 2 := by
    nlinarith
  have h2 : ((σ + 3 * δ / 4) * T) ^ 2 / 2 - σ ^ 2 * T ^ 2 / 2 - 2 * (δ ^ 2 / 64) * T ^ 2 =
      T ^ 2 * (3 / 4 * δ * σ + 9 * δ ^ 2 / 32 - δ ^ 2 / 32) := by ring
  have h3 : 0 < 3 / 4 * δ * σ + 9 * δ ^ 2 / 32 - δ ^ 2 / 32 := by nlinarith
  have := mul_pos hT0 h3
  linarith

/-- Case 1 of the proof of Theorem 1.5 (p. 20): a certificate cannot have its threshold
parameter above `√(5+3c)+δ` infinitely often. -/
lemma cert_eventually_lt {c : ℝ} (hc : 0 < c) {D : CertificateData} {t : ℕ → ℝ}
    (hD : BaseSetting c D t)
    {l : ℕ} {S : (k : ℕ) → Finset (Fin (D.graph k).n)} {a lam : ℕ → ℝ}
    (h : AsymptoticCertificate D t l S a lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, lam k < Real.sqrt (5 + 3 * c) + δ := by
  obtain ⟨e, f, he, hf, ⟨-, -, h3⟩, -⟩ := h
  set σ := Real.sqrt (5 + 3 * c) with hσ
  have hσ2 : σ ^ 2 = 5 + 3 * c := Real.sq_sqrt (by positivity)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have htt := t_tendsto hc hD
  have htpos : ∀ᶠ k in atTop, 0 < t k := hD.2.mono fun k hk => hk.2.2
  set ε : ℝ := δ ^ 2 / 64 with hεdef
  have hε : 0 < ε := by positivity
  have hE3 := eventually_abs_le_of_smallO he (show 0 < δ/4 by positivity) htpos
  have hf' : SmallO f (fun k => (t k)^2) := hf
  have hE4 := eventually_abs_le_of_smallO hf' hε (htpos.mono fun k hk => by positivity)
  have hE5 : ∀ᶠ k in atTop, max 1 (6 * (5 + 3 * c) / ε) ≤ t k := htt.eventually_ge_atTop _
  filter_upwards [h3, hD.2, hE3, hE4, hE5] with k hk hs he3 he4 he5
  by_contra hlam
  push Not at hlam
  obtain ⟨hunit, hPhi, htk⟩ := hs
  obtain ⟨hlt1, hcov⟩ := hk
  set n := (D.graph k).n
  set T := t k
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) he5
  have hT2 : 6 * (5 + 3 * c) / ε ≤ T := le_trans (le_max_right _ _) he5
  -- the family
  set X := (S k).image fun j => normalizedDirection (D.vectors k) (D.root k) j
  have hXu : ∀ x ∈ X, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact norm_normalizedDirection _ _ _ (hunit _) (hunit _) (hlt1 j hj)
  have hXc : (X.card : ℝ) ≤ n := by
    have h1 : X.card ≤ (S k).card := Finset.card_image_le
    have h2 : (S k).card ≤ n := by simpa using Finset.card_le_univ (S k)
    exact_mod_cast h1.trans h2
  -- threshold
  set s := lam k * T - e k
  have hs1 : (σ + 3 * δ / 4) * T ≤ s := by
    have := (abs_le.1 he3).2
    have : (σ + δ) * T ≤ lam k * T := mul_le_mul_of_nonneg_right hlam htk.le
    nlinarith
  have hcov' := hcov
  unfold IsCover at hcov'
  have hub := gaussProb_exists_le X hXu s
  have hPs : PhiTail s ≤ Real.exp (-((σ + 3 * δ / 4) * T) ^ 2 / 2) := by
    have hpos : 0 < (σ + 3 * δ / 4) * T := by positivity
    exact (phiTail_antitone hs1).trans (fact_2_3 _ hpos).2
  -- n > 0 and log n bound
  have hPT := fact_2_3 T htk
  have hnpos : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have : PhiTail T = 0 := by
        have h53 : (0:ℝ) < 5 + 3 * c := by positivity
        have hne : (-1 / (5 + 3 * c) : ℝ) ≠ 0 := div_ne_zero (by norm_num) h53.ne'
        rw [hPhi, show ((n:ℕ):ℝ) = 0 by exact_mod_cast h0]
        exact Real.zero_rpow hne
      linarith [phiTail_pos T]
    · exact_mod_cast h0
  set q : ℝ := T / (1 + T ^ 2) * (1 / Real.sqrt (2 * Real.pi)) with hq
  have hqpos : 0 < q := by positivity
  have hlogq : -(6 * T) ≤ Real.log q := by
    have hinv : Real.log q = -Real.log q⁻¹ := by rw [Real.log_inv, neg_neg]
    have h1 : Real.log q⁻¹ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hpi : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_four]
    have h2 : q⁻¹ ≤ 6 * T := by
      rw [hq]
      have hspos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      rw [show (T / (1 + T ^ 2) * (1 / Real.sqrt (2 * Real.pi)))⁻¹ =
        (1 + T ^ 2) * Real.sqrt (2 * Real.pi) / T by field_simp]
      rw [div_le_iff₀ htk]
      nlinarith
    linarith
  have hlogn : Real.log n ≤ (5 + 3 * c) * (T ^ 2 / 2 + 6 * T) := by
    have hlow : q * Real.exp (-T ^ 2 / 2) ≤ (n:ℝ) ^ (-1/(5+3*c)) := hPhi ▸ hPT.1
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul hqpos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow hnpos] at this
    have h53 : (0:ℝ) < 5 + 3 * c := by positivity
    have hk1 : (-1/(5+3*c)) * Real.log n = -(Real.log n / (5 + 3 * c)) := by ring
    have hk2 : Real.log n / (5 + 3 * c) ≤ -(Real.log q) + T ^ 2 / 2 := by
      rw [hk1] at this; linarith
    rw [div_le_iff₀ h53] at hk2
    nlinarith
  have hchain : Real.exp (-f k) ≤ n * Real.exp (-((σ + 3 * δ / 4) * T) ^ 2 / 2) :=
    hcov'.trans (hub.trans (mul_le_mul hXc hPs (phiTail_pos s).le hnpos.le))
  have hlog := Real.log_le_log (Real.exp_pos _) hchain
  rw [Real.log_exp, Real.log_mul hnpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hf1 : f k ≤ ε * T ^ 2 := (abs_le.1 he4).2
  have hT2' : 6 * (5 + 3 * c) ≤ ε * T := by
    rw [div_le_iff₀ hε] at hT2; linarith
  rw [← hσ2] at hlogn hT2'
  exact final_arith hδ hσ0 htk hlog (hεdef ▸ hf1) hlogn (hεdef ▸ hT2')

lemma potential_le (c a lam : ℝ) (hc : 0 < c) (ha : |a| ≤ corrBound c) :
    potential c a lam ≤ lam := by
  unfold potential
  have ha2 : a ^ 2 < 1 := by
    have := corrBound_lt_one c hc.le
    have := abs_nonneg a; nlinarith [sq_abs a]
  have hs : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs1 : Real.sqrt (1 - a ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
  have h1 : 1 ≤ 1 / Real.sqrt (1 - a ^ 2) := by rw [le_div_iff₀ hs]; linarith
  have hK : 0 ≤ 3 * (1 + c) / (1 + 4 * c) := by positivity
  nlinarith

lemma potential_sub (c a l1 l2 : ℝ) : potential c a l1 - potential c a l2 = l1 - l2 := by
  unfold potential; ring

/-- One propagation step (Lemma 2.8 + Lemma 3.1 + Case 1/Case 2 of pp. 20–21). -/
lemma step {c : ℝ} (hc : 0 < c) (hcD : c < cDagger) {D : CertificateData} {t : ℕ → ℝ}
    (hD : BaseSetting c D t) {τ : ℝ} (hτ0 : 0 < τ) (hτν : τ < nuZero c / 2)
    (hext : ExtensionStep c D t τ)
    (hτμ : τ ≤ mu c / 4) {l : ℕ} (hl : 1 ≤ l)
    {S : (k : ℕ) → Finset (Fin (D.graph k).n)} {a lam : ℕ → ℝ}
    (ha : ∀ k, |a k| ≤ corrBound c) (hlam : ∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5 + 3 * c))
    (hcert : AsymptoticCertificate D t l S a lam) :
    ∃ (S' : (k : ℕ) → Finset (Fin (D.graph k).n)) (a' lam' : ℕ → ℝ),
      (∀ k, |a' k| ≤ corrBound c) ∧ (∀ k, 0 ≤ lam' k ∧ lam' k ≤ Real.sqrt (5 + 3 * c)) ∧
      AsymptoticCertificate D t (l + 1) S' a' lam' ∧
      ∀ᶠ k in atTop, potential c (a k) (lam k) + mu c / 2 ≤ potential c (a' k) (lam' k) := by
  have hc2 : c < 1/2 := hcD.trans cDagger_lt_half
  have hμ := mu_pos c hc hcD
  obtain ⟨y, hy, Snew, hnew⟩ := hext l hl S a lam ha hlam hcert
  have h31 : ∀ k, |transB (a k) (y k)| ≤ corrBound c ∧
      mu c - τ ≤ potential c (transB (a k) (y k)) (nextLambda c (a k) (lam k) (y k) τ) -
        potential c (a k) (lam k) := fun k =>
    lemma_3_1 c hc hcD (a k) (lam k) (y k) τ
      (Set.mem_prod.2 ⟨Set.mem_Icc.2 (abs_le.1 (ha k)), Set.mem_Icc.2 (hlam k)⟩) (hy k)
      (by linarith)
  refine ⟨Snew, fun k => transB (a k) (y k),
    fun k => min (nextLambda c (a k) (lam k) (y k) τ) (Real.sqrt (5 + 3 * c)),
    fun k => (h31 k).1, fun k => ⟨le_min ?_ (Real.sqrt_nonneg _), min_le_right _ _⟩,
    cert_lower hD hnew (fun k => min_le_left _ _), ?_⟩
  · have := nextLambda_ge c (a k) (lam k) (y k) τ hc hc2 (ha k) (hlam k) (hy k) (h31 k).1
    have := nuZero_pos c hc hc2
    linarith
  · filter_upwards [cert_eventually_lt hc hD hnew (show 0 < mu c / 4 by positivity)] with k hk
    have hpk := (h31 k).2
    have hd := potential_sub c (transB (a k) (y k))
      (min (nextLambda c (a k) (lam k) (y k) τ) (Real.sqrt (5 + 3 * c)))
      (nextLambda c (a k) (lam k) (y k) τ)
    have hmin : nextLambda c (a k) (lam k) (y k) τ - mu c / 4 ≤
        min (nextLambda c (a k) (lam k) (y k) τ) (Real.sqrt (5 + 3 * c)) := by
      skip
      rcases le_total (nextLambda c (a k) (lam k) (y k) τ) (Real.sqrt (5 + 3 * c)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    linarith

lemma iterate {c : ℝ} (hc : 0 < c) (hcD : c < cDagger) {D : CertificateData} {t : ℕ → ℝ}
    (hD : BaseSetting c D t) {τ : ℝ} (hτ0 : 0 < τ) (hτν : τ < nuZero c / 2)
    (hext : ExtensionStep c D t τ) (hτμ : τ ≤ mu c / 4)
    {S₁ : (k : ℕ) → Finset (Fin (D.graph k).n)}
    (h1 : AsymptoticCertificate D t 1 S₁ (fun _ => -(1/2 : ℝ)) (fun _ => Real.sqrt 3)) :
    ∀ m : ℕ, ∃ (S : (k : ℕ) → Finset (Fin (D.graph k).n)) (a lam : ℕ → ℝ),
      (∀ k, |a k| ≤ corrBound c) ∧ (∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5 + 3 * c)) ∧
      AsymptoticCertificate D t (m + 1) S a lam ∧
      ∀ᶠ k in atTop, potential c (-(1/2)) (Real.sqrt 3) + m * (mu c / 2) ≤
        potential c (a k) (lam k) := by
  intro m
  induction m with
  | zero =>
    refine ⟨S₁, fun _ => -(1/2 : ℝ), fun _ => Real.sqrt 3, fun k => ?_, fun k => ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_sqrt (by linarith)⟩, h1, Eventually.of_forall fun k => by simp⟩
    rw [abs_neg, abs_of_pos (by norm_num)]; exact half_le_corrBound c hc.le
  | succ m ih =>
    obtain ⟨S, a, lam, ha, hlam, hcert, hpot⟩ := ih
    obtain ⟨S', a', lam', ha', hlam', hcert', hpot'⟩ :=
      step hc hcD hD hτ0 hτν hext hτμ (by omega) ha hlam hcert
    refine ⟨S', a', lam', ha', hlam', hcert', ?_⟩
    filter_upwards [hpot, hpot'] with k hk hk'
    push_cast; linarith

/-- **Abstract contradiction argument** (proof of Theorem 1.5, pp. 20–21): under the base setting,
an extension step of the shape of Lemma 2.8 (for every admissible `τ`) rules out a level-1
certificate with parameters `(-1/2, √3)`. -/
theorem no_certificate {c : ℝ} (hc : 0 < c) (hcD : c < cDagger) {D : CertificateData}
    {t : ℕ → ℝ} (hB : BaseSetting c D t)
    (hext : ∀ τ : ℝ, 0 < τ → τ < nuZero c / 2 → ExtensionStep c D t τ)
    {S₁ : (k : ℕ) → Finset (Fin (D.graph k).n)}
    (h1 : AsymptoticCertificate D t 1 S₁ (fun _ => -(1/2 : ℝ)) (fun _ => Real.sqrt 3)) :
    False := by
  have hc2 : c < 1/2 := hcD.trans cDagger_lt_half
  have hμ := mu_pos c hc hcD
  have hν := nuZero_pos c hc hc2
  set τ := min (nuZero c / 4) (mu c / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτν : τ < nuZero c / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτμ : τ ≤ mu c / 4 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.sqrt (5 + 3 * c) -
    potential c (-(1/2)) (Real.sqrt 3)) / (mu c / 2))
  obtain ⟨S, a, lam, ha, hlam, -, hpot⟩ :=
    iterate hc hcD hB hτ0 hτν (hext τ hτ0 hτν) hτμ h1 m
  obtain ⟨k, hk⟩ := hpot.exists
  have h1' := potential_le c (a k) (lam k) hc (ha k)
  have h2' := (hlam k).2
  rw [div_lt_iff₀ (by positivity)] at hm
  linarith


/-! ## Robust part -/

lemma gauss_Icc_le (s s' : ℝ) (h : s ≤ s') : (gaussianReal 0 1).real (Set.Icc s s') ≤ s' - s := by
  have hle : gaussianReal 0 1 (Set.Icc s s') ≤ ENNReal.ofReal (s' - s) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ∫⁻ x in Set.Icc s s', gaussianPDF 0 1 x ≤ ∫⁻ _x in Set.Icc s s', 1 := by
          refine lintegral_mono fun x => ?_
          unfold gaussianPDF
          rw [ENNReal.ofReal_le_one]
          unfold gaussianPDFReal
          have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1:NNReal):ℝ)) := by
            rw [Real.one_le_sqrt]
            have := Real.pi_gt_three; push_cast; linarith
          have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1:NNReal):ℝ))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have := sq_nonneg (x - 0); push_cast
            have : -(x - 0) ^ 2 / (2 * 1) ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
            linarith
          have h3 : 0 ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1:NNReal):ℝ))) := (Real.exp_pos _).le
          calc (Real.sqrt (2 * Real.pi * ((1:NNReal):ℝ)))⁻¹ *
                Real.exp (-(x - 0) ^ 2 / (2 * ((1:NNReal):ℝ))) ≤ 1 * 1 := by
                apply mul_le_mul _ h2 h3 zero_le_one
                exact inv_le_one_of_one_le₀ h1
            _ = 1 := one_mul 1
      _ = ENNReal.ofReal (s' - s) := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  exact this

lemma gaussProb_Icc_inner {d : ℕ} (x : Space d) (hx : ‖x‖ = 1) (s s' : ℝ) (h : s ≤ s') :
    gaussProb {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'} ≤ s' - s := by
  let L : StrongDual ℝ (Space d) := innerSL ℝ x
  have hmap : (stdGaussian (Space d)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm, hx]
  have hset : {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'} = L ⁻¹' Set.Icc s s' := by
    ext g; simp [L, real_inner_comm]
  unfold gaussProb
  rw [hset, ← map_measureReal_apply L.continuous.measurable measurableSet_Icc, hmap]
  exact gauss_Icc_le s s' h

/-- Raising the cover threshold from `s` to `s'` costs at most `|X|·(s'-s)`. -/
lemma cover_shift {d : ℕ} (X : Finset (Space d)) (hX : ∀ x ∈ X, ‖x‖ = 1) (s s' δ : ℝ)
    (h : s ≤ s') (hc : IsCover X s δ) : IsCover X s' (δ - X.card * (s' - s)) := by
  unfold IsCover at *
  have hsub : {g : Space d | ∃ x ∈ X, s ≤ ⟪g, x⟫} ⊆
      {g | ∃ x ∈ X, s' ≤ ⟪g, x⟫} ∪ ⋃ x ∈ X, {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'} := by
    intro g ⟨x, hx, hg⟩
    by_cases h' : s' ≤ ⟪g, x⟫
    · exact Or.inl ⟨x, hx, h'⟩
    · push Not at h'
      exact Or.inr (Set.mem_biUnion hx ⟨hg, h'.le⟩)
  have h1 := measureReal_mono (μ := stdGaussian (Space d)) hsub
  have h2 := measureReal_union_le (μ := stdGaussian (Space d)) {g : Space d | ∃ x ∈ X, s' ≤ ⟪g, x⟫}
    (⋃ x ∈ X, {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'})
  have h3 : (stdGaussian (Space d)).real (⋃ x ∈ X, {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'}) ≤
      X.card * (s' - s) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ x ∈ X, (stdGaussian (Space d)).real {g : Space d | s ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ s'}
        ≤ ∑ _x ∈ X, (s' - s) := Finset.sum_le_sum fun x hx => gaussProb_Icc_inner x (hX x hx) s s' h
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold gaussProb at *
  linarith

lemma sqrt_ratio_ge (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2) :
    Real.sqrt 3 - 8 * κ ≤ Real.sqrt ((3/2 - κ)/(1/2 + κ)) ∧ Real.sqrt ((3/2 - κ)/(1/2 + κ)) ≤ Real.sqrt 3 := by
  have hpos : 0 < 1/2 + κ := by linarith
  have hf : (3/2 - κ)/(1/2 + κ) = 3 - 4 * κ / (1/2 + κ) := by field_simp; ring
  have hf3 : (3/2 - κ)/(1/2 + κ) ≤ 3 := by
    rw [hf]; have : 0 ≤ 4 * κ / (1/2 + κ) := by positivity
    linarith
  have hf0 : 0 ≤ (3/2 - κ)/(1/2 + κ) := div_nonneg (by linarith) hpos.le
  have h8 : 3 - 8 * κ ≤ (3/2 - κ)/(1/2 + κ) := by
    rw [hf]
    have : 4 * κ / (1/2 + κ) ≤ 8 * κ := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  refine ⟨?_, Real.sqrt_le_sqrt hf3⟩
  set f := (3/2 - κ)/(1/2 + κ)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsf : Real.sqrt f ^ 2 = f := Real.sq_sqrt hf0
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hf0' : 0 ≤ Real.sqrt f := Real.sqrt_nonneg _
  have hs31 : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hle : Real.sqrt f ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hf3
  -- (√3 - √f)(√3 + √f) = 3 - f ≤ 8κ and √3 + √f ≥ 1
  nlinarith [mul_nonneg (sub_nonneg.2 hle) hf0']

lemma robust_base {c : ℝ} {D : CertificateData} {t : ℕ → ℝ}
    (hD : RobustSetting c D t) : BaseSetting c D t := by
  obtain ⟨hn, κ, -, hev⟩ := hD
  exact ⟨hn, hev.mono fun _ hk => ⟨hk.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩⟩

/-- The level-1 certificate from robust local covers. -/
lemma robust_level_one {c : ℝ} (hc : 0 < c) {D : CertificateData} {t : ℕ → ℝ}
    (hD : RobustSetting c D t) :
    AsymptoticCertificate D t 1
      (fun k => by classical exact (D.region k).filter fun j => (D.graph k).G.Adj (D.root k) j)
      (fun _ => -(1/2 : ℝ)) (fun _ => Real.sqrt 3) := by
  classical
  have htt := t_tendsto hc (robust_base hD)
  obtain ⟨hn, κ, hκ, hev⟩ := hD
  have hκs : ∀ᶠ k in atTop, κ k < 1/2 := hκ.eventually (gt_mem_nhds (by norm_num))
  refine ⟨fun _ => 0, fun _ => Real.log 8, ?_, ?_, ⟨?_, ⟨κ, hκ, ?_⟩, ?_⟩, ?_⟩
  · unfold SmallO; simp
  · unfold SmallOSq SmallO
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp htt)
  · exact Eventually.of_forall fun _ => by norm_num
  · filter_upwards [hev] with k hk
    intro j hj
    have hadj : (D.graph k).G.Adj (D.root k) j := (Finset.mem_filter.1 hj).2
    have := hk.2.2.1 _ _ hadj
    rwa [sub_neg_eq_add]
  · filter_upwards [hev, hκs] with k hk hks
    obtain ⟨-, hv1, hve, -, -, -, hroot, hcov⟩ := hk
    refine ⟨fun j hj => ?_, ?_⟩
    · have hadj : (D.graph k).G.Adj (D.root k) j := (Finset.mem_filter.1 hj).2
      have := hve _ _ hadj
      rw [abs_le] at this; rw [abs_lt]; constructor <;> linarith
    · have hc1 := hcov (D.root k) hroot
      unfold robustDirections at hc1
      refine isCover_mono (by convert hc1) (by simp) ?_
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · filter_upwards [hev] with k hk
    intro j hj
    obtain ⟨hjW, hadj⟩ := Finset.mem_filter.1 hj
    exact ⟨hjW, D.root k, hk.2.2.2.2.2.2.1, ⟨rfl, hk.2.2.2.2.2.2.1⟩, hadj⟩

lemma bound_eq {n : ℕ} {c t : ℝ} (hc : 0 < c) (hP : PhiTail t = (n : ℝ) ^ (-1/(5+3*c))) :
    (n : ℝ) / 4 * PhiTail t = (1/4 : ℝ) * (n : ℝ) ^ ((4+3*c)/(5+3*c)) := by
  have h53 : (0:ℝ) < 5 + 3 * c := by positivity
  have hn : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have hne : (-1 / (5 + 3 * c) : ℝ) ≠ 0 := div_ne_zero (by norm_num) h53.ne'
      rw [show ((n:ℕ):ℝ) = 0 by exact_mod_cast h0, Real.zero_rpow hne] at hP
      linarith [phiTail_pos t]
    · exact_mod_cast h0
  rw [hP, show (4+3*c)/(5+3*c) = 1 + (-1/(5+3*c)) by field_simp; ring, Real.rpow_add hn,
    Real.rpow_one]
  ring

/-- `t² ≤ 2 log n` from `Φ̄(t) = n^{-1/(5+3c)}`, hence `64 t ≤ n` once `n ≥ 8192`. -/
lemma t_small {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hn : 8192 ≤ n)
    (hP : PhiTail t = (n : ℝ) ^ (-1/(5+3*c))) : 64 * t ≤ n := by
  have hn0 : (0:ℝ) < n := by have : (8192:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hn1 : (1:ℝ) ≤ n := by have : (8192:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h53 : (0:ℝ) < 5 + 3 * c := by positivity
  have hup := (fact_2_3 t ht).2
  have hge : (n:ℝ)⁻¹ ≤ (n : ℝ) ^ (-1/(5+3*c)) := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    rw [le_div_iff₀ h53]; nlinarith
  have h1 : (n:ℝ)⁻¹ ≤ Real.exp (-t^2/2) := by rw [← hP] at hge; linarith
  have h2 : -Real.log n ≤ -t^2/2 := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_inv, Real.log_exp] at this
  have h3 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  have ht2 : t^2 ≤ 2 * n := by linarith
  have h8 : (8192:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem kms_main (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), n₀ ≤ I.n → ThreeColorable I →
    (maxDeg I : ℝ) ≤ (I.n : ℝ)^(sparseExponent c) →
    ∀ (d : ℕ) (v : Fin I.n → Space d), (∀ i, ‖v i‖ = 1) →
      (∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ 1 / (I.n : ℝ)^2) →
      ∀ t : ℝ, 0 < t → PhiTail t = (I.n : ℝ)^(-1/(5+3*c)) →
        ∀ M : MatchingSelector I, ValidSelector I M →
          (1/8 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤ kmsExpectation I v t M := by
  classical
  by_contra hcon
  have hcon' : ∀ k : ℕ, ∃ I : Graph3, k + 8192 ≤ I.n ∧ ThreeColorable I ∧
      (maxDeg I : ℝ) ≤ (I.n:ℝ)^(sparseExponent c) ∧ ∃ d, ∃ v : Fin I.n → Space d,
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ 1 / (I.n : ℝ)^2) ∧
      ∃ t : ℝ, 0 < t ∧ PhiTail t = (I.n:ℝ)^(-1/(5+3*c)) ∧
      ∃ M : MatchingSelector I, ValidSelector I M ∧
      kmsExpectation I v t M < (1/8) * (I.n:ℝ)^((4+3*c)/(5+3*c)) := by
    intro k
    by_contra h
    apply hcon
    refine ⟨k + 8192, fun I hI h3 hdeg d v hv1 hv t ht hP M hM => ?_⟩
    by_contra hlt
    push Not at hlt
    exact h ⟨I, hI, h3, hdeg, d, v, hv1, hv, t, ht, hP, M, hM, hlt⟩
  choose I hn h3 hdeg d v hv1 hv t ht hP M hM hlt using hcon'
  set κ : ℕ → ℝ := fun k => 1 / ((I k).n : ℝ)^2 with hκdef
  have hnR : ∀ k, (8192:ℝ) ≤ (I k).n := fun k => by
    have : 8192 ≤ (I k).n := le_trans (Nat.le_add_left _ _) (hn k)
    exact_mod_cast this
  have hκ0 : ∀ k, 0 ≤ κ k := fun k => by simp only [hκdef]; positivity
  have hκ8 : ∀ k, 8 * κ k * ((I k).n : ℝ) * ((I k).n : ℝ) = 8 := fun k => by
    simp only [hκdef]; have := hnR k; field_simp
  have hκh : ∀ k, κ k < 1/2 := fun k => by
    have h1 := hnR k
    simp only [hκdef]
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hW : ∀ k, ∃ W : Finset (Fin (I k).n), W.Nonempty ∧ ∀ i ∈ W,
      IsCover (robustDirections (I k) (v k) W i)
        (t k * Real.sqrt ((3/2 - κ k)/(1/2 + κ k))) (1/4) := by
    intro k
    rcases lemma_1_3_robust (I k) (d k) (v k) (hv1 k) (κ k) (hκ0 k) (hκh k) (hv k) (t k) (ht k)
      (M k) (hM k) with h | h
    · exfalso
      have hb := bound_eq hc (hP k)
      have hpos : 0 < ((I k).n : ℝ) ^ ((4+3*c)/(5+3*c)) :=
        Real.rpow_pos_of_pos (by linarith [hnR k]) _
      have hlk := hlt k
      have : ((I k).n : ℝ) / 2 * PhiTail (t k) = 2 * (((I k).n : ℝ) / 4 * PhiTail (t k)) := by ring
      rw [this, hb] at h
      linarith
    · exact h
  choose W hWne hWc using hW
  let D : CertificateData :=
    { graph := I, dim := d, vectors := v, root := fun k => (hWne k).choose, region := W }
  have hD : RobustSetting c D t := by
    refine ⟨tendsto_atTop_mono (fun k => le_trans (Nat.le_add_right k 8192) (hn k)) tendsto_id,
      κ, ?_, Eventually.of_forall fun k => ?_⟩
    · simp only [hκdef]
      have h1 : Tendsto (fun k => ((I k).n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k => le_trans (Nat.le_add_right k 8192) (hn k)) tendsto_id)
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp h1)
    refine ⟨h3 k, hv1 k, hv k, hdeg k, hP k, ht k, (hWne k).choose_spec, ?_⟩
    intro i hi
    have hc0 := hWc k i hi
    have hunit : ∀ x ∈ robustDirections (I k) (v k) (W k) i, ‖x‖ = 1 := by
      intro x hx
      unfold robustDirections at hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hadj := (Finset.mem_filter.1 hj).2
      have := hv k i j hadj
      refine norm_normalizedDirection _ _ _ (hv1 k i) (hv1 k j) ?_
      rw [abs_lt]; rw [abs_le] at this; constructor <;> linarith [hκh k]
    obtain ⟨hlow, hup⟩ := sqrt_ratio_ge (κ k) (hκ0 k) (hκh k)
    have hst : t k * Real.sqrt ((3/2 - κ k)/(1/2 + κ k)) ≤ Real.sqrt 3 * t k := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hup (ht k).le
    have hsh := cover_shift _ hunit _ _ _ hst hc0
    refine isCover_mono hsh le_rfl ?_
    have hcard : ((robustDirections (I k) (v k) (W k) i).card : ℝ) ≤ (I k).n := by
      unfold robustDirections
      have h1 := Finset.card_image_le (s := (W k).filter fun j => (I k).G.Adj i j)
        (f := fun j => normalizedDirection (v k) i j)
      have h2 := Finset.card_le_univ ((W k).filter fun j => (I k).G.Adj i j)
      rw [Fintype.card_fin] at h2
      exact_mod_cast h1.trans h2
    have htn := t_small hc (ht k) (le_trans (Nat.le_add_left _ _) (hn k)) (hP k)
    have hgap : Real.sqrt 3 * t k - t k * Real.sqrt ((3/2 - κ k)/(1/2 + κ k)) ≤ 8 * κ k * t k := by
      nlinarith [ht k]
    have hcn0 : (0:ℝ) ≤ (robustDirections (I k) (v k) (W k) i).card := Nat.cast_nonneg _
    have hgap0 : 0 ≤ Real.sqrt 3 * t k - t k * Real.sqrt ((3/2 - κ k)/(1/2 + κ k)) := by linarith
    have h1 : ((robustDirections (I k) (v k) (W k) i).card : ℝ) *
        (Real.sqrt 3 * t k - t k * Real.sqrt ((3/2 - κ k)/(1/2 + κ k))) ≤
        ((I k).n : ℝ) * (8 * κ k * t k) :=
      mul_le_mul hcard hgap hgap0 (by linarith [hnR k])
    have h2 : ((I k).n : ℝ) * (8 * κ k * t k) * ((I k).n : ℝ) = 8 * t k := by
      have := hκ8 k; nlinarith
    have h3' : ((I k).n : ℝ) * (8 * κ k * t k) ≤ 1/8 := by
      have hn0 : (0:ℝ) < (I k).n := by linarith [hnR k]
      have : ((I k).n : ℝ) * (8 * κ k * t k) * ((I k).n : ℝ) ≤ 1/8 * ((I k).n : ℝ) := by
        rw [h2]; linarith
      exact le_of_mul_le_mul_right this hn0
    linarith
  exact no_certificate hc hcD (robust_base hD)
    (fun τ hτ0 hτν l hl S a lam ha hlam hcert =>
      lemma_2_8_robust c hc hcD D t hD τ hτ0 hτν l hl S a lam ha hlam hcert)
    (robust_level_one hc hD)

end RecGaussColoring.Main.T15KG

open RecGaussColoring.Main in
theorem solution (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), n₀ ≤ I.n → ThreeColorable I →
    (maxDeg I : ℝ) ≤ (I.n : ℝ)^(sparseExponent c) →
    ∀ (d : ℕ) (v : Fin I.n → Space d), (∀ i, ‖v i‖ = 1) →
      (∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ 1 / (I.n : ℝ)^2) →
      ∀ t : ℝ, 0 < t → PhiTail t = (I.n : ℝ)^(-1/(5+3*c)) →
        ∀ M : MatchingSelector I, ValidSelector I M →
          (1/8 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤ kmsExpectation I v t M :=
  RecGaussColoring.Main.T15KG.kms_main c hc hcD
