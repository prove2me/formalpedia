-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.lemma_c_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:29:55.308393+00:00
-- url     : https://prove2.me/submissions/19e63f98-a10c-470f-bd49-1e52f2e4544c

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon
import Theorems.hex_7c.hex_ce.Thm_MuonLastIterate110_Stochastic_lemma_3_2
import Theorems.hex_66.hex_3b.Thm_MuonLastIterate110_Stochastic_lemma_c_4

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MuonLastIterate110.Stochastic
namespace C5aux

variable {m n : ℕ}

lemma M_succ (S : Muon m n) (z : ℕ → Mat m n) (k : ℕ) :
    S.M z (k + 1) = S.β (k + 1) • S.M z k + (1 - S.β (k + 1)) • (S.g z (k + 1) + z (k + 1)) :=
  rfl

lemma W_succ (S : Muon m n) (z : ℕ → Mat m n) (k : ℕ) :
    S.W z (k + 1 + 1) = S.W z (k + 1) - S.η (k + 1) • Phi S.J S.ε (S.N z (k + 1)) := rfl

lemma N_succ (S : Muon m n) (z : ℕ → Mat m n) (k : ℕ) :
    S.N z (k + 1) = S.θ (k + 1) • S.M z (k + 1) + (1 - S.θ (k + 1)) • (S.g z (k + 1) + z (k + 1)) :=
  rfl

lemma grad_cont {F : Mat m n → ℝ} {L Finf : ℝ} (hF : Assumption31 F L Finf) :
    Continuous (gradient F) :=
  (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hF.2.1.le]; exact hF.2.2.2 x y).continuous

lemma g_diff (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf) (hJ : 1 ≤ S.J)
    (hε : 0 ≤ S.ε) (z : ℕ → Mat m n) (k : ℕ) (hη : 0 ≤ S.η (k + 1)) :
    ‖S.g z (k + 1) - S.g z (k + 1 + 1)‖ ≤ L * uJ S.J * S.η (k + 1) := by
  have h3 := (lemma_3_2 S.J hJ).2 m n S.ε hε (S.N z (k + 1))
  have hPhi : ‖Phi S.J S.ε (S.N z (k + 1))‖ ≤ uJ S.J := h3.2.1.trans h3.2.2.1
  have hL := hF.2.2.2 (S.W z (k + 1)) (S.W z (k + 1 + 1))
  have hd : S.W z (k + 1) - S.W z (k + 1 + 1) = S.η (k + 1) • Phi S.J S.ε (S.N z (k + 1)) := by
    rw [W_succ]; abel
  have hL0 : 0 ≤ L := hF.2.1.le
  calc ‖S.g z (k + 1) - S.g z (k + 1 + 1)‖ ≤ L * ‖S.W z (k + 1) - S.W z (k + 1 + 1)‖ := hL
    _ = L * (S.η (k + 1) * ‖Phi S.J S.ε (S.N z (k + 1))‖) := by
        rw [hd, norm_smul, Real.norm_of_nonneg hη]
    _ ≤ L * (S.η (k + 1) * uJ S.J) := by gcongr
    _ = L * uJ S.J * S.η (k + 1) := by ring

lemma memProd_succ (β : ℕ → ℝ) {s t : ℕ} (h : s ≤ t + 1) :
    memProd β s (t + 1) = memProd β s t * β (t + 1) := by
  unfold memProd; exact Finset.prod_Icc_succ_top h β

lemma memProd_self (β : ℕ → ℝ) (t : ℕ) : memProd β t t = β t := by simp [memProd]

lemma memProd_empty (β : ℕ → ℝ) (t : ℕ) : memProd β (t + 1) t = 1 := by simp [memProd]

lemma memProd_nonneg (β : ℕ → ℝ) (hβ : ∀ t, 1 ≤ t → 0 ≤ β t) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    0 ≤ memProd β s t :=
  Finset.prod_nonneg fun j hj => hβ j (le_trans hs (Finset.mem_Icc.1 hj).1)

/-- deterministic tracking bound -/
noncomputable def ybd (β η : ℕ → ℝ) (c K : ℝ) (t : ℕ) : ℝ :=
  memProd β 1 t * c + K * ∑ s ∈ Finset.Icc 2 t, memProd β s t * η (s - 1)

lemma ybd_one (β η : ℕ → ℝ) (c K : ℝ) : ybd β η c K 1 = β 1 * c := by
  simp [ybd, memProd]

lemma ybd_succ (β η : ℕ → ℝ) (c K : ℝ) (k : ℕ) :
    ybd β η c K (k + 1 + 1) = β (k + 1 + 1) * (ybd β η c K (k + 1) + K * η (k + 1)) := by
  unfold ybd
  rw [memProd_succ β (by omega : 1 ≤ k + 1 + 1), Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1 + 1)]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [memProd_succ β (by simp at hs; omega : s ≤ k + 1 + 1)])]
  rw [memProd_self]
  have h : ∑ s ∈ Finset.Icc 2 (k + 1), memProd β s (k + 1) * β (k + 1 + 1) * η (s - 1)
      = β (k + 1 + 1) * ∑ s ∈ Finset.Icc 2 (k + 1), memProd β s (k + 1) * η (s - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [h, show k + 1 + 1 - 1 = k + 1 by omega]; ring

noncomputable def vsum (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, (1 - β s) ^ 2 * memProd β (s + 1) t ^ 2

lemma vsum_zero (β : ℕ → ℝ) : vsum β 0 = 0 := by simp [vsum]

lemma vsum_succ (β : ℕ → ℝ) (k : ℕ) :
    vsum β (k + 1) = β (k + 1) ^ 2 * vsum β k + (1 - β (k + 1)) ^ 2 := by
  unfold vsum
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [memProd_succ β (by simp at hs; omega : s + 1 ≤ k + 1)])]
  rw [memProd_empty, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by ring
  · ring

noncomputable def Xp (β : ℕ → ℝ) (z : ℕ → Mat m n) : ℕ → Mat m n
  | 0 => 0
  | k + 1 => β (k + 1) • Xp β z k + (1 - β (k + 1)) • z (k + 1)

lemma e_sub_X (S : Muon m n) (z : ℕ → Mat m n) (k : ℕ) :
    S.e z (k + 1) - Xp S.β z (k + 1) = S.β (k + 1) • (S.M z k - S.g z (k + 1) - Xp S.β z k) := by
  simp only [Muon.e, M_succ, Xp]; module


lemma track (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf) (hJ : 1 ≤ S.J)
    (hε : 0 ≤ S.ε) (hη : ∀ t, 1 ≤ t → 0 < S.η t) (hβ0 : ∀ t, 1 ≤ t → 0 ≤ S.β t)
    (z : ℕ → Mat m n) (k : ℕ) :
    ‖S.e z (k + 1) - Xp S.β z (k + 1)‖ ≤
      ybd S.β S.η ‖S.M₀ - gradient S.F S.W₁‖ (L * uJ S.J) (k + 1) := by
  induction k with
  | zero =>
    rw [e_sub_X, ybd_one, norm_smul, Real.norm_of_nonneg (hβ0 1 le_rfl)]
    simp only [Xp, sub_zero]; exact le_rfl
  | succ k ih =>
    rw [e_sub_X, ybd_succ, norm_smul, Real.norm_of_nonneg (hβ0 _ (by omega))]
    have hdec : S.M z (k + 1) - S.g z (k + 1 + 1) - Xp S.β z (k + 1)
        = (S.e z (k + 1) - Xp S.β z (k + 1)) + (S.g z (k + 1) - S.g z (k + 1 + 1)) := by
      simp only [Muon.e]; abel
    rw [hdec]
    gcongr
    · exact hβ0 _ (by omega)
    · exact (norm_add_le _ _).trans (add_le_add ih
        (g_diff S L Finf hF hJ hε z k (hη _ (by omega)).le))

lemma memProd_one_eq (β : ℕ → ℝ) (k : ℕ) : memProd β 1 (k + 1) = β 1 * memProd β 2 (k + 1) := by
  induction k with
  | zero => simp [memProd]
  | succ k ih =>
    rw [memProd_succ β (by omega : 1 ≤ k + 1 + 1), memProd_succ β (by omega : 2 ≤ k + 1 + 1), ih]
    ring

lemma ybd_nonneg (β η : ℕ → ℝ) (c K : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hη : ∀ t, 1 ≤ t → 0 < η t) (t : ℕ) : 0 ≤ ybd β η c K t := by
  unfold ybd
  refine add_nonneg (mul_nonneg (memProd_nonneg β hβ0 le_rfl t) hc) (mul_nonneg hK ?_)
  refine Finset.sum_nonneg fun s hs => mul_nonneg (memProd_nonneg β hβ0 (by simp at hs; omega) t)
    (hη _ (by simp at hs; omega)).le

lemma vsum_nonneg (β : ℕ → ℝ) (t : ℕ) : 0 ≤ vsum β t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma r_eq (S : Muon m n) (z : ℕ → Mat m n) (k : ℕ) :
    S.r z (k + 1) = S.θ (k + 1) • S.e z (k + 1) + (1 - S.θ (k + 1)) • z (k + 1) := by
  simp only [Muon.r, Muon.e, N_succ]; module

section Prob
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ mΩ) (ζ : ℕ → Ω → Mat m n) (σ : ℝ)

lemma zeta_meas (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hβ1 : ∀ t, 1 ≤ t → S.β t < 1) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (ζ (k + 1)) := by
  have hgc := grad_cont hF
  have h1 := (hnoise (k + 1)).2.1
  have h2 := ((hnoise k).2.1).mono (ℱ.mono k.le_succ) le_rfl
  have h3 := (hgc.measurable.comp (hnoise k).1).mono (ℱ.mono k.le_succ) le_rfl
  have hne : (1 - S.β (k + 1)) ≠ 0 := by have := hβ1 (k + 1) (by omega); linarith
  have heq : ζ (k + 1) = fun ω => (1 - S.β (k + 1))⁻¹ •
      (S.M (fun s => ζ s ω) (k + 1) - S.β (k + 1) • S.M (fun s => ζ s ω) k)
        - gradient S.F (S.W (fun s => ζ s ω) (k + 1)) := by
    funext ω
    rw [M_succ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]
    simp only [Muon.g]; abel
  rw [heq]
  exact (((h1.sub (h2.const_smul (S.β (k + 1)))).const_smul (1 - S.β (k + 1))⁻¹).sub h3).stronglyMeasurable

lemma zeta_memLp (S : Muon m n) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    MemLp (ζ (k + 1)) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hnoise k).2.2.1.aestronglyMeasurable).2 (hnoise k).2.2.2.2.1

lemma zeta_sq (S : Muon m n) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    ∫ ω, ‖ζ (k + 1) ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  rw [← integral_condExp (ℱ.le k)]
  calc ∫ ω, (μ[(fun ω => ‖ζ (k + 1) ω‖ ^ 2) | ℱ k]) ω ∂μ ≤ ∫ _ω, σ ^ 2 ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const _) (hnoise k).2.2.2.2.2
    _ = σ ^ 2 := by simp

noncomputable def Xm (S : Muon m n) (k : ℕ) : Ω → Mat m n :=
  fun ω => Xp S.β (fun s => ζ s ω) k

lemma Xm_succ (S : Muon m n) (k : ℕ) :
    Xm ζ S (k + 1) = fun ω => S.β (k + 1) • Xm ζ S k ω + (1 - S.β (k + 1)) • ζ (k + 1) ω := rfl

lemma Xm_sm (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hβ1 : ∀ t, 1 ≤ t → S.β t < 1) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (Xm ζ S k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    rw [Xm_succ]
    exact ((ih.mono (ℱ.mono k.le_succ)).const_smul (S.β (k + 1))).add
      ((zeta_meas μ ℱ ζ σ S L Finf hF hβ1 hnoise k).const_smul (1 - S.β (k + 1)))

lemma Xm_memLp (S : Muon m n) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    MemLp (Xm ζ S k) 2 μ := by
  induction k with
  | zero =>
    have h0 : Xm ζ S 0 = fun _ => (0 : Mat m n) := rfl
    rw [h0]; exact memLp_const 0
  | succ k ih =>
    rw [Xm_succ]
    exact (ih.const_smul (S.β (k + 1))).add ((zeta_memLp μ ℱ ζ σ S hnoise k).const_smul (1 - S.β (k + 1)))

lemma cross (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hβ1 : ∀ t, 1 ≤ t → S.β t < 1) (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    ∫ ω, ⟪Xm ζ S k ω, ζ (k + 1) ω⟫ ∂μ = 0 := by
  have hX := Xm_memLp μ ℱ ζ σ S hnoise k
  have hZ := zeta_memLp μ ℱ ζ σ S hnoise k
  have hint : Integrable (fun ω => ⟪Xm ζ S k ω, ζ (k + 1) ω⟫) μ := by
    refine Integrable.mono' ((memLp_two_iff_integrable_sq_norm hX.1).1 hX |>.add
      ((memLp_two_iff_integrable_sq_norm hZ.1).1 hZ)) (hX.1.inner hZ.1) ?_
    filter_upwards with ω
    have h1 := abs_real_inner_le_norm (Xm ζ S k ω) (ζ (k + 1) ω)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Xm ζ S k ω‖ - ‖ζ (k + 1) ω‖), norm_nonneg (Xm ζ S k ω), norm_nonneg (ζ (k + 1) ω)]
  have hce := condExp_bilin_of_aestronglyMeasurable_left (m := ℱ k) (innerSL ℝ)
    (Xm_sm μ ℱ ζ σ S L Finf hF hβ1 hnoise k).aestronglyMeasurable
    (f := Xm ζ S k) (g := ζ (k + 1)) hint (hnoise k).2.2.1
  rw [← integral_condExp (ℱ.le k)]
  have h0 := (hnoise k).2.2.2.1
  calc ∫ ω, (μ[(fun ω => ⟪Xm ζ S k ω, ζ (k + 1) ω⟫) | ℱ k]) ω ∂μ
      = ∫ ω, innerSL ℝ (Xm ζ S k ω) ((μ[ζ (k + 1) | ℱ k]) ω) ∂μ := by
        apply integral_congr_ae; exact hce
    _ = ∫ _ω, (0 : ℝ) ∂μ := by
        apply integral_congr_ae; filter_upwards [h0] with ω hω; simp [hω]
    _ = 0 := by simp

lemma Xm_sq (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ S.β t) (hβ1 : ∀ t, 1 ≤ t → S.β t < 1)
    (hnoise : NoiseModel S μ ℱ ζ σ) (k : ℕ) :
    ∫ ω, ‖Xm ζ S k ω‖ ^ 2 ∂μ ≤ σ ^ 2 * vsum S.β k := by
  induction k with
  | zero => simp [Xm, Xp, vsum_zero]
  | succ k ih =>
    have hX := Xm_memLp μ ℱ ζ σ S hnoise k
    have hZ := zeta_memLp μ ℱ ζ σ S hnoise k
    have hX2 := (memLp_two_iff_integrable_sq_norm hX.1).1 hX
    have hZ2 := (memLp_two_iff_integrable_sq_norm hZ.1).1 hZ
    have hint : Integrable (fun ω => ⟪Xm ζ S k ω, ζ (k + 1) ω⟫) μ := by
      refine Integrable.mono' (hX2.add hZ2) (hX.1.inner hZ.1) ?_
      filter_upwards with ω
      have h1 := abs_real_inner_le_norm (Xm ζ S k ω) (ζ (k + 1) ω)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖Xm ζ S k ω‖ - ‖ζ (k + 1) ω‖), norm_nonneg (Xm ζ S k ω),
        norm_nonneg (ζ (k + 1) ω)]
    set b := S.β (k + 1)
    have hpt : (fun ω => ‖Xm ζ S (k + 1) ω‖ ^ 2) = fun ω =>
        b ^ 2 * ‖Xm ζ S k ω‖ ^ 2 + (1 - b) ^ 2 * ‖ζ (k + 1) ω‖ ^ 2
          + (2 * b * (1 - b)) * ⟪Xm ζ S k ω, ζ (k + 1) ω⟫ := by
      funext ω
      rw [Xm_succ]
      simp only
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [hpt, integral_add (by exact (hX2.const_mul _).add (hZ2.const_mul _)) (hint.const_mul _),
      integral_add (hX2.const_mul _) (hZ2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, cross μ ℱ ζ σ S L Finf hF hβ1 hnoise k, vsum_succ]
    have hzs := zeta_sq μ ℱ ζ σ S hnoise k
    have hb0 : 0 ≤ b := hβ0 _ (by omega)
    nlinarith [sq_nonneg b, sq_nonneg (1 - b)]

lemma l1_le_sqrt (f : Ω → Mat m n) (hf : MemLp f 2 μ) (A : ℝ) (hA : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ A) :
    ∫ ω, ‖f ω‖ ∂μ ≤ Real.sqrt A := by
  have hi : Integrable (fun ω => ‖f ω‖) μ := (hf.integrable (by norm_num)).norm
  have h2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  set a := ∫ ω, ‖f ω‖ ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
  have hv : 0 ≤ ∫ ω, (‖f ω‖ - a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun ω => (‖f ω‖ - a) ^ 2) = fun ω => ‖f ω‖ ^ 2 - 2 * a * ‖f ω‖ + a ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add (f := fun ω => ‖f ω‖ ^ 2 - 2 * a * ‖f ω‖) (g := fun _ => a ^ 2)
    (by exact h2.sub (hi.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω => ‖f ω‖ ^ 2) (g := fun ω => 2 * a * ‖f ω‖) h2 (hi.const_mul _),
    integral_const_mul] at hv
  simp only [integral_const, probReal_univ, one_smul] at hv
  have : a ^ 2 ≤ A := by nlinarith
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt A := Real.sqrt_le_sqrt this

lemma lint_bound (f X Z : Ω → Mat m n) (y c A B : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hA : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ A)
    (hB : ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ B) (hf : ∀ ω, ‖f ω‖ ≤ y + ‖X ω‖ + c * ‖Z ω‖) :
    ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ENNReal.ofReal (y + Real.sqrt A + c * Real.sqrt B) := by
  have hXi : Integrable (fun ω => ‖X ω‖) μ := (hX.integrable (by norm_num)).norm
  have hZi : Integrable (fun ω => ‖Z ω‖) μ := (hZ.integrable (by norm_num)).norm
  have hgi : Integrable (fun ω => y + ‖X ω‖ + c * ‖Z ω‖) μ :=
    ((integrable_const y).add hXi).add (hZi.const_mul c)
  calc ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (y + ‖X ω‖ + c * ‖Z ω‖) ∂μ := by
        apply lintegral_mono; intro ω
        show ‖f ω‖ₑ ≤ ENNReal.ofReal _
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf ω)
    _ = ENNReal.ofReal (∫ ω, (y + ‖X ω‖ + c * ‖Z ω‖) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi]
        filter_upwards with ω; positivity
    _ ≤ ENNReal.ofReal (y + Real.sqrt A + c * Real.sqrt B) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_add (f := fun ω => y + ‖X ω‖) (g := fun ω => c * ‖Z ω‖)
            (by exact (integrable_const y).add hXi) (hZi.const_mul c),
          integral_add (f := fun _ => y) (g := fun ω => ‖X ω‖) (integrable_const y) hXi,
          integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        have h1 := l1_le_sqrt μ X hX A hA
        have h2 := l1_le_sqrt μ Z hZ B hB
        nlinarith

end Prob

end C5aux
end MuonLastIterate110.Stochastic

open MuonLastIterate110.Stochastic

set_option maxHeartbeats 1000000 in
open MuonLastIterate110.Stochastic.C5aux in
theorem solution {m n : ℕ} (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hJ : 1 ≤ S.J) (hε : 0 ≤ S.ε)
    (η₀ p α₀ q : ℝ) (hη₀ : 0 < η₀) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1) (hq : 0 < q) (hq' : q < 1)
    (hpq : q < p) (hsched : S.PolySchedule η₀ p α₀ q) (hθ : S.ThetaChoice)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (ζ : ℕ → Ω → Mat m n) (σ : ℝ) (hnoise : NoiseModel S μ ℱ ζ σ) :
    (∃ K : ℝ, ∀ᶠ t : ℕ in atTop,
        ∫⁻ ω, ‖S.e (fun s => ζ s ω) t‖ₑ ∂μ
          ≤ ENNReal.ofReal (K * ((t : ℝ) ^ (-q / 2) + (t : ℝ) ^ (q - p)))) ∧
    (∃ K : ℝ, ∀ᶠ t : ℕ in atTop,
        ∫⁻ ω, ‖S.r (fun s => ζ s ω) t‖ₑ ∂μ
          ≤ ENNReal.ofReal (K * ((t : ℝ) ^ (-q / 2) + (t : ℝ) ^ (q - p)))) ∧
    (3 / 4 < p → p ≤ 1 → 2 * (1 - p) < q → q < 2 * p - 1 →
        (∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
            ∫⁻ ω, ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞) := by
  have hp0 : 0 < p := by linarith
  have hη : ∀ t, 1 ≤ t → 0 < S.η t := fun t ht => by
    rw [(hsched t ht).1]
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hpow : ∀ t : ℕ, 1 ≤ t → 0 < (t : ℝ) ^ (-q) ∧ (t : ℝ) ^ (-q) ≤ 1 := fun t ht =>
    ⟨by have : (0 : ℝ) < t := by exact_mod_cast ht
        positivity,
     Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht) (by linarith)⟩
  have hβ0 : ∀ t, 1 ≤ t → 0 ≤ S.β t := fun t ht => by
    rw [(hsched t ht).2]; nlinarith [hpow t ht]
  have hβ1 : ∀ t, 1 ≤ t → S.β t < 1 := fun t ht => by
    rw [(hsched t ht).2]; nlinarith [hpow t ht]
  have hθ' : ∀ t, 1 ≤ t → 0 ≤ S.θ t ∧ S.θ t ≤ 1 ∧ 1 - S.θ t ≤ 1 - S.β t := by
    intro t ht
    rcases hθ with h | h
    · rw [h t ht]; have := hβ1 t ht; refine ⟨by norm_num, le_rfl, by linarith⟩
    · rw [h t ht]; exact ⟨hβ0 t ht, (hβ1 t ht).le, le_rfl⟩
  have h32 := lemma_3_2 S.J hJ
  have hu : 0 ≤ uJ S.J := h32.1.2.2.1.le.trans h32.1.2.2.2
  set c := ‖S.M₀ - gradient S.F S.W₁‖ with hc_def
  have hc : 0 ≤ c := norm_nonneg _
  set Lu := L * uJ S.J with hLu_def
  have hLu : 0 ≤ Lu := mul_nonneg hF.2.1.le hu
  set bnd : ℕ → ℝ := fun t =>
    ybd S.β S.η c Lu t + |σ| * Real.sqrt (vsum S.β t) + (1 - S.β t) * |σ| with hbnd
  have hbnd0 : ∀ t, 1 ≤ t → 0 ≤ bnd t := fun t ht => by
    simp only [hbnd]
    have := ybd_nonneg S.β S.η c Lu hc hLu hβ0 hη t
    have := hβ1 t ht
    have := abs_nonneg σ
    have := Real.sqrt_nonneg (vsum S.β t)
    positivity
  -- per-time bounds
  have hall : ∀ k : ℕ,
      (∫⁻ ω, ‖S.e (fun s => ζ s ω) (k + 1)‖ₑ ∂μ ≤ ENNReal.ofReal (bnd (k + 1))) ∧
      (∫⁻ ω, ‖S.r (fun s => ζ s ω) (k + 1)‖ₑ ∂μ ≤ ENNReal.ofReal (bnd (k + 1))) := by
    intro k
    have hy := ybd_nonneg S.β S.η c Lu hc hLu hβ0 hη (k + 1)
    have hcb : 0 ≤ 1 - S.β (k + 1) := by have := hβ1 (k + 1) (by omega); linarith
    have hX := Xm_memLp μ ℱ ζ σ S hnoise (k + 1)
    have hZ := zeta_memLp μ ℱ ζ σ S hnoise k
    have hA := Xm_sq μ ℱ ζ σ S L Finf hF hβ0 hβ1 hnoise (k + 1)
    have hB := zeta_sq μ ℱ ζ σ S hnoise k
    have hconv : ybd S.β S.η c Lu (k + 1) + Real.sqrt (σ ^ 2 * vsum S.β (k + 1))
        + (1 - S.β (k + 1)) * Real.sqrt (σ ^ 2) = bnd (k + 1) := by
      simp only [hbnd]
      rw [Real.sqrt_mul' _ (vsum_nonneg _ _), Real.sqrt_sq_eq_abs]
    have he : ∀ ω, ‖S.e (fun s => ζ s ω) (k + 1)‖ ≤
        ybd S.β S.η c Lu (k + 1) + ‖Xm ζ S (k + 1) ω‖ := fun ω => by
      have h1 := track S L Finf hF hJ hε hη hβ0 (fun s => ζ s ω) k
      have h2 := norm_le_insert' (S.e (fun s => ζ s ω) (k + 1)) (Xm ζ S (k + 1) ω)
      simp only [Xm] at h2 ⊢
      linarith
    constructor
    · rw [← hconv]
      refine lint_bound μ _ _ _ _ _ _ _ hy hcb hX hZ hA hB fun ω => ?_
      have := he ω
      have := mul_nonneg hcb (norm_nonneg (ζ (k + 1) ω))
      linarith
    · rw [← hconv]
      refine lint_bound μ _ _ _ _ _ _ _ hy hcb hX hZ hA hB fun ω => ?_
      obtain ⟨t0, t1, t2⟩ := hθ' (k + 1) (by omega)
      rw [r_eq]
      have h1 := norm_add_le (S.θ (k + 1) • S.e (fun s => ζ s ω) (k + 1))
        ((1 - S.θ (k + 1)) • ζ (k + 1) ω)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg t0, Real.norm_of_nonneg (by linarith)] at h1
      have := he ω
      have hen := norm_nonneg (S.e (fun s => ζ s ω) (k + 1))
      have hzn := norm_nonneg (ζ (k + 1) ω)
      nlinarith
  -- asymptotics
  obtain ⟨-, ⟨K2, hK2⟩, ⟨K3, hK3⟩⟩ := lemma_c_4 α₀ q η₀ p hα₀ hα₀' hq hq' hη₀ hp0 S.β S.η
    (fun t ht => (hsched t ht).2) (fun t ht => (hsched t ht).1)
  set K := (c / η₀ + Lu) * max K2 0 + |σ| * Real.sqrt (max K3 0) + |σ| with hK
  have hev : ∀ᶠ t : ℕ in atTop, bnd t ≤ K * ((t : ℝ) ^ (-q / 2) + (t : ℝ) ^ (q - p)) := by
    filter_upwards [hK2, hK3, eventually_ge_atTop 2] with t h2 h3 ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    have htpos : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    set T : ℝ := ((k + 2 : ℕ) : ℝ) with hT
    set SS := ∑ s ∈ Finset.Icc 2 (k + 2), memProd S.β s (k + 2) * S.η (s - 1) with hSS
    have hη1 : S.η 1 = η₀ := by rw [(hsched 1 le_rfl).1]; simp
    have hSS2 : memProd S.β 2 (k + 2) * η₀ ≤ SS := by
      rw [← hη1]
      have := Finset.single_le_sum (f := fun s => memProd S.β s (k + 2) * S.η (s - 1))
        (s := Finset.Icc 2 (k + 2)) (fun s hs => mul_nonneg (memProd_nonneg S.β hβ0
          (by simp at hs; omega) _) (hη _ (by simp at hs; omega)).le)
        (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩ : 2 ∈ Finset.Icc 2 (k + 2))
      simpa using this
    have hR1 : memProd S.β 1 (k + 2) ≤ SS / η₀ := by
      rw [show k + 2 = (k + 1) + 1 by omega, memProd_one_eq, ← show k + 2 = (k + 1) + 1 by omega]
      rw [le_div_iff₀ hη₀]
      have h0 := memProd_nonneg S.β hβ0 (by norm_num : 1 ≤ 2) (k + 2)
      have hb1 := (hβ1 1 le_rfl).le
      have hb0 := hβ0 1 le_rfl
      have : S.β 1 * memProd S.β 2 (k + 2) ≤ memProd S.β 2 (k + 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hη₀.le]
    have hSS0 : 0 ≤ SS := Finset.sum_nonneg fun s hs => mul_nonneg (memProd_nonneg S.β hβ0
          (by simp at hs; omega) _) (hη _ (by simp at hs; omega)).le
    have hyb : ybd S.β S.η c Lu (k + 2) ≤ (c / η₀ + Lu) * (max K2 0 * T ^ (q - p)) := by
      have hT1 : SS ≤ max K2 0 * T ^ (q - p) :=
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have : ybd S.β S.η c Lu (k + 2) ≤ (c / η₀ + Lu) * SS := by
        unfold ybd
        rw [← hSS]
        have : memProd S.β 1 (k + 2) * c ≤ SS / η₀ * c := mul_le_mul_of_nonneg_right hR1 hc
        rw [div_mul_eq_mul_div, mul_div_assoc] at this
        nlinarith [mul_comm (c / η₀) SS, div_eq_mul_inv c η₀]
      exact this.trans (mul_le_mul_of_nonneg_left hT1 (by positivity))
    have hsq : Real.sqrt (vsum S.β (k + 2)) ≤ Real.sqrt (max K3 0) * T ^ (-q / 2) := by
      have h3' : vsum S.β (k + 2) ≤ max K3 0 * T ^ (-q) :=
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc Real.sqrt (vsum S.β (k + 2)) ≤ Real.sqrt (max K3 0 * T ^ (-q)) := Real.sqrt_le_sqrt h3'
        _ = Real.sqrt (max K3 0) * T ^ (-q / 2) := by
          rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow (T ^ (-q)),
            ← Real.rpow_mul (by positivity)]
          ring_nf
    have hbt : 1 - S.β (k + 2) ≤ T ^ (-q / 2) := by
      rw [(hsched (k + 2) (by omega)).2]
      have : T ^ (-q) ≤ T ^ (-q / 2) := Real.rpow_le_rpow_of_exponent_le htpos (by linarith)
      have := hpow (k + 2) (by omega)
      nlinarith
    have ha := Real.rpow_nonneg (show (0 : ℝ) ≤ T by linarith) (-q / 2)
    have hb := Real.rpow_nonneg (show (0 : ℝ) ≤ T by linarith) (q - p)
    have hA0 : 0 ≤ (c / η₀ + Lu) * max K2 0 := by
      have := le_max_right K2 0; positivity
    have hB0 : 0 ≤ |σ| * Real.sqrt (max K3 0) := by positivity
    have hs0 := abs_nonneg σ
    simp only [hbnd]
    nlinarith [mul_nonneg hA0 ha, mul_nonneg hB0 hb, mul_nonneg hs0 hb,
      mul_le_mul_of_nonneg_left hsq hs0, mul_le_mul_of_nonneg_right hbt hs0]
  refine ⟨⟨K, ?_⟩, ⟨K, ?_⟩, ?_⟩
  · filter_upwards [hev, eventually_ge_atTop 1] with t h ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact (hall k).1.trans (ENNReal.ofReal_le_ofReal h)
  · filter_upwards [hev, eventually_ge_atTop 1] with t h ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact (hall k).2.trans (ENNReal.ofReal_le_ofReal h)
  · intro hp hp' hq2 hq2'
    clear_value K bnd Lu c
    have hK0 : 0 ≤ K := by
      rw [hK]
      have h1 : 0 ≤ c / η₀ + Lu := add_nonneg (div_nonneg hc hη₀.le) hLu
      exact add_nonneg (add_nonneg (mul_nonneg h1 (le_max_right K2 0))
        (mul_nonneg (abs_nonneg σ) (Real.sqrt_nonneg _))) (abs_nonneg σ)
    have hs1 : Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (-p - q / 2)) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -p - q / 2 < -1))
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hs2 : Summable (fun t : ℕ => ((t : ℝ) + 1) ^ (q - 2 * p)) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : q - 2 * p < -1))
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hsum : Summable (fun t : ℕ => S.η (t + 1) * bnd (t + 1)) := by
      refine Summable.of_norm_bounded_eventually_nat ((hs1.add hs2).mul_left (η₀ * K)) ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hev] with t ht
      have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (hη _ (by omega)).le (hbnd0 _ (by omega))),
        (hsched (t + 1) (by omega)).1]
      push_cast at ht ⊢
      calc η₀ * ((t : ℝ) + 1) ^ (-p) * bnd (t + 1)
          ≤ η₀ * ((t : ℝ) + 1) ^ (-p) * (K * (((t : ℝ) + 1) ^ (-q / 2) + ((t : ℝ) + 1) ^ (q - p))) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = η₀ * K * (((t : ℝ) + 1) ^ (-p - q / 2) + ((t : ℝ) + 1) ^ (q - 2 * p)) := by
            rw [show -p - q / 2 = -p + -q / 2 by ring, show q - 2 * p = -p + (q - p) by ring,
              Real.rpow_add hT, Real.rpow_add hT]
            ring
    have hnn : ∀ t : ℕ, 0 ≤ S.η (t + 1) * bnd (t + 1) := fun t =>
      mul_nonneg (hη _ (by omega)).le (hbnd0 _ (by omega))
    refine (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' t : ℕ, S.η (t + 1) * bnd (t + 1)))).ne
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine ENNReal.tsum_le_tsum fun t => ?_
    rw [ENNReal.ofReal_mul (hη _ (by omega)).le]
    gcongr
    exact (hall t).2
