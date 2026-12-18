-- Prove2me | solution 1 for ReputationExit.proposition_3_design_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:28:51.6787+00:00
-- url     : https://prove2.me/submissions/4f68db88-681c-4a05-abc3-ea811bdfc89b

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
import Theorems.hex_28.hex_dd.Thm_AGT_nash_existence

set_option autoImplicit false

-- ===== part L3A =====


namespace ReputationExit.ValueAux

open Filter Topology Finset

lemma pmf_summable {C : Type*} (τ : PMF C) : Summable (fun c => (τ c).toReal) :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

lemma pmf_tsum_toReal {C : Type*} (τ : PMF C) : ∑' c, (τ c).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top τ c), PMF.tsum_coe]; simp

lemma w_summable {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (τ c).toReal * g c) :=
  Summable.of_norm_bounded ((pmf_summable τ).mul_right K) (fun c => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg)

lemma w_const {C : Type*} (τ : PMF C) (k : ℝ) : ∑' c, (τ c).toReal * k = k := by
  rw [(pmf_summable τ).tsum_mul_right, pmf_tsum_toReal, one_mul]

lemma w_mono {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') (hle : ∀ c, g c ≤ g' c) :
    ∑' c, (τ c).toReal * g c ≤ ∑' c, (τ c).toReal * g' c :=
  Summable.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hle c) ENNReal.toReal_nonneg)
    (w_summable τ g K hg) (w_summable τ g' K' hg')

lemma w_le_const {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, g c ≤ k) : ∑' c, (τ c).toReal * g c ≤ k := by
  calc _ ≤ ∑' c, (τ c).toReal * k := w_mono τ g (fun _ => k) K |k| hg (fun _ => le_refl _) hle
    _ = k := w_const τ k

lemma const_le_w {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, k ≤ g c) : k ≤ ∑' c, (τ c).toReal * g c := by
  calc k = ∑' c, (τ c).toReal * k := (w_const τ k).symm
    _ ≤ _ := w_mono τ (fun _ => k) g |k| K (fun _ => le_refl _) hg hle

lemma w_abs_le {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    |∑' c, (τ c).toReal * g c| ≤ K := by
  rw [abs_le]; constructor
  · exact const_le_w τ g K (-K) hg (fun c => (abs_le.mp (hg c)).1)
  · exact w_le_const τ g K K hg (fun c => (abs_le.mp (hg c)).2)

lemma w_add {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') :
    ∑' c, (τ c).toReal * (g c + g' c) = ∑' c, (τ c).toReal * g c + ∑' c, (τ c).toReal * g' c := by
  simp_rw [mul_add]; exact (w_summable τ g K hg).tsum_add (w_summable τ g' K' hg')

lemma w_pure {C : Type*} (c0 : C) (g : C → ℝ) : ∑' c, ((PMF.pure c0) c).toReal * g c = g c0 := by
  rw [tsum_eq_single c0]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Standing bounds on an environment used by the value estimates. -/
structure Bounds (δ q B : ℝ) : Prop where
  hδ : 0 ≤ δ
  hq : 0 ≤ q
  hB : 0 ≤ B
  hss : ∀ r c y, 0 ≤ E.survSig r c y
  hsum : ∀ r c, ∑ y, E.survSig r c y ≤ q
  hpay : ∀ r c, |E.pay r c| ≤ B

lemma depth_succ (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (t : ℕ)
    (h : E.History) :
    E.depthValue δ τ σS (t + 1) h = δ * ∑' c, (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
  simp only [Env.depthValue, Finset.mul_sum, mul_assoc]

lemma sum_ss_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (c : E.C) (g : Y → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hg : ∀ y, |g y| ≤ K) : |∑ y, E.survSig r c y * g y| ≤ q * K := by
  calc |∑ y, E.survSig r c y * g y| ≤ ∑ y, |E.survSig r c y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, E.survSig r c y * K := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hb.hss r c y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hb.hss r c y)
    _ = (∑ y, E.survSig r c y) * K := by rw [Finset.sum_mul]
    _ ≤ q * K := mul_le_mul_of_nonneg_right (hb.hsum r c) hK

lemma depth_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) : ∀ t h, |E.depthValue δ τ σS t h| ≤ B * (δ * q) ^ t := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, mul_one]
    exact w_abs_le (τ h) _ B (fun c => hb.hpay _ c)
  | succ t ih =>
    intro h
    rw [depth_succ, abs_mul, abs_of_nonneg hb.hδ]
    have hK : 0 ≤ B * (δ * q) ^ t := mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
    have := w_abs_le (τ h)
      (fun c => ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]))
      (q * (B * (δ * q) ^ t))
      (fun c => sum_ss_abs E hb (σS h) c (fun y => E.depthValue δ τ σS t (h ++ [(y, c)])) _ hK
        (fun y => ih _))
    calc δ * |_| ≤ δ * (q * (B * (δ * q) ^ t)) := mul_le_mul_of_nonneg_left this hb.hδ
      _ = B * (δ * q) ^ (t + 1) := by ring

/-- Partial sums of the continuation value. -/
noncomputable def psum (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ)
    (h : E.History) : ℝ :=
  ∑ t ∈ Finset.range T, E.depthValue δ τ σS t h

lemma psum_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑ t ∈ Finset.range T, B * (δ * q) ^ t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => depth_abs_le E hb τ σS t h)

lemma psum_succ {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    psum E δ τ σS (T + 1) h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])) := by
  set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have hpb : ∀ c, |E.pay (σS h) c| ≤ B := fun c => hb.hpay _ c
  have hrest : ∀ c, |δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])|
      ≤ δ * (q * M) := fun c => by
    rw [abs_mul, abs_of_nonneg hb.hδ]
    exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb _ c
      (fun y => psum E δ τ σS T (h ++ [(y, c)])) M hM
      (fun y => psum_abs_le E hb τ σS T _)) hb.hδ
  rw [w_add (τ h) _ _ B (δ * (q * M)) hpb hrest]
  unfold psum
  rw [Finset.sum_range_succ']
  simp only [depth_succ]
  rw [add_comm]
  congr 1
  have hsum : ∀ x ∈ Finset.range T, Summable (fun c => (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)])) := fun x _ =>
    w_summable (τ h) _ (q * (B * (δ * q) ^ x)) (fun c => sum_ss_abs E hb (σS h) c
      (fun y => E.depthValue δ τ σS x (h ++ [(y, c)])) _
      (mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
      (fun y => depth_abs_le E hb τ σS x _))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
  congr 1; funext c
  rw [← Finset.mul_sum]
  have : ∑ y, E.survSig (σS h) c y * ∑ t ∈ range T, E.depthValue δ τ σS t (h ++ [(y, c)]) =
      ∑ x ∈ range T, ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)]) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [this]; ring

lemma bell_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (W : E.History → ℝ) (h : E.History)
    (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h', |W h'| ≤ K) (c : E.C) :
    |E.pay r c + δ * ∑ y, E.survSig r c y * W (h ++ [(y, c)])| ≤ B + δ * (q * K) := by
  refine (abs_add_le _ _).trans (add_le_add (hb.hpay r c) ?_)
  rw [abs_mul, abs_of_nonneg hb.hδ]
  exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb r c _ K hK (fun y => hW _)) hb.hδ

lemma psum_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) :
    ∀ T h, psum E δ τ σS T h ≤ V h + K * (δ * q) ^ T := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).1]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' + k| ≤ K + k := fun h' =>
      (abs_add_le _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * M)) (B + δ * (q * (K + k)))
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (bell_abs E hb (σS h) (fun h' => V h' + k) h (K + k) (add_nonneg hK hk) hVk)
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine h1.trans ?_
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) + k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          δ * ((∑ y, E.survSig (σS h) c y) * k) := fun c => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |δ * ((∑ y, E.survSig (σS h) c y) * k)| ≤ δ * (q * k) := fun c => by
      rw [abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := w_le_const (τ h) _ (δ * (q * k)) (δ * (q * k)) hkb
      (fun c => le_trans (le_abs_self _) (hkb c))
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma V_le_psum {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) :
    ∀ T h, V h - K * (δ * q) ^ T ≤ psum E δ τ σS T h := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).2]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' - k| ≤ K + k := fun h' =>
      (abs_sub _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * (K + k))) (B + δ * (q * M))
      (bell_abs E hb (σS h) (fun h' => V h' - k) h (K + k) (add_nonneg hK hk) hVk)
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine le_trans ?_ h1
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) - k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          (-(δ * ((∑ y, E.survSig (σS h) c y) * k))) := fun c => by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |-(δ * ((∑ y, E.survSig (σS h) c y) * k))| ≤ δ * (q * k) := fun c => by
      rw [abs_neg, abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := const_le_w (τ h) _ (δ * (q * k)) (-(δ * (q * k))) hkb
      (fun c => by have := hkb c; rw [abs_le] at this; exact this.1)
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma depth_summable {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Summable (fun t => E.depthValue δ τ σS t h) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)
    (fun t => by rw [Real.norm_eq_abs]; exact depth_abs_le E hb τ σS t h)

lemma psum_tendsto {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Tendsto (fun T => psum E δ τ σS T h) atTop (𝓝 (E.contValue δ τ σS h)) :=
  (depth_summable E hb hdq τ σS h).hasSum.tendsto_sum_nat

/-- Verification theorem (upper bound): a bounded supersolution of the Bellman equation bounds
the continuation value. -/
theorem cont_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) (h : E.History) :
    E.contValue δ τ σS h ≤ V h := by
  have hlim : Tendsto (fun T : ℕ => V h + K * (δ * q) ^ T) atTop (𝓝 (V h + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (psum_tendsto E hb hdq τ σS h) hlim
    (fun T => psum_le_V E hb τ σS V K hK hV hbell T h)

/-- Verification theorem (lower bound). -/
theorem V_le_cont {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) (h : E.History) :
    V h ≤ E.contValue δ τ σS h := by
  have hlim : Tendsto (fun T : ℕ => V h - K * (δ * q) ^ T) atTop (𝓝 (V h - K * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (psum_tendsto E hb hdq τ σS h)
    (fun T => V_le_psum E hb τ σS V K hK hV hbell T h)

lemma psum_abs_le' {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  refine (psum_abs_le E hb τ σS T h).trans ?_
  exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)

lemma cont_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    |E.contValue δ τ σS h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  have hlim := psum_tendsto E hb hdq τ σS h
  have := (continuous_abs.tendsto _).comp hlim
  exact le_of_tendsto' this (fun T => psum_abs_le' E hb hdq τ σS T h)

/-- Bellman decomposition of the continuation value. -/
theorem cont_eq {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue δ τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])) := by
  set M := ∑' t : ℕ, B * (δ * q) ^ t
  have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have h1 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (E.contValue δ τ σS h)) :=
    (psum_tendsto E hb hdq τ σS h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (∑' c, (τ h c).toReal *
      (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])))) := by
    simp_rw [psum_succ E hb]
    apply tendsto_tsum_of_dominated_convergence (bound := fun c => (τ h c).toReal * (B + δ * (q * M)))
      ((pmf_summable (τ h)).mul_right _)
    · intro c
      apply Tendsto.const_mul
      apply Tendsto.const_add
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact (psum_tendsto E hb hdq τ σS _).const_mul _
    · apply Eventually.of_forall
      intro T c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM
        (fun h' => psum_abs_le' E hb hdq τ σS T h') c) ENNReal.toReal_nonneg
  exact tendsto_nhds_unique h1 h2



lemma depth_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS t (h ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, ih]

lemma cont_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS h := by
  unfold Env.contValue
  have := depth_congr_ext E δ τ τ' σS h hτ
  congr 1; funext t; simpa using this t []

/-- Lemma 1: consistency forces the belief `1` after any action other than `cstar`. -/
lemma belief_one (cstar : E.C) (p : ℝ) (hp : 0 < p) (σ : E.Strategy) (μ : E.History → ℝ)
    (hc : E.IsConsistent cstar p σ μ) (h : E.History) (hh : ∃ yc ∈ h, yc.2 ≠ cstar) :
    μ h = 1 := by
  obtain ⟨yc, hyc, hne⟩ := hh
  obtain ⟨τn, hpos, -, hlim⟩ := hc
  have hcom : E.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  have hL : ∀ k, 0 < E.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, E.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma cont_nonneg {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (hpay : ∀ r c, 0 ≤ E.pay r c) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : 0 ≤ E.contValue δ τ σS h := by
  have := V_le_cont E hb hdq τ σS (fun _ => 0) 0 le_rfl (fun _ => by simp)
    (fun h => by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact const_le_w (τ h) _ B 0 (fun c => hb.hpay _ c) (fun c => hpay _ c)) h
  simpa using this


lemma depth_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS' t (h' ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g, hs g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g, hs g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, List.append_assoc, ih]

lemma cont_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS' h' := by
  unfold Env.contValue
  have := depth_shift E δ τ τ' σS σS' h h' hτ hs
  congr 1; funext t; simpa using this t []


end ReputationExit.ValueAux

-- ===== part L3B =====


namespace ReputationExit.ValueAux

open Filter Topology

noncomputable section

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Equilibrium continuation value (`δ = 1`). -/
def Wg (σ : E.Strategy) (h : E.History) : ℝ := E.contValue 1 σ.long σ.short h

/-- Value of taking `c` at `h` and then following `σ`. -/
def Qg (σ : E.Strategy) (h : E.History) (c : E.C) : ℝ :=
  E.pay (σ.short h) c + 1 * ∑ y, E.survSig (σ.short h) c y * Wg E σ (h ++ [(y, c)])

/-- Histories containing an action other than `cstar`. -/
def Rev (cstar : E.C) (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cstar

variable {E}

lemma Rev_ext {cstar : E.C} {h : E.History} (hr : Rev E cstar h) (g : E.History) :
    Rev E cstar (h ++ g) := by
  obtain ⟨x, hx, hne⟩ := hr; exact ⟨x, List.mem_append_left _ hx, hne⟩

lemma Rev_snoc {cstar : E.C} (h : E.History) (y : Y) {c : E.C} (hc : c ≠ cstar) :
    Rev E cstar (h ++ [(y, c)]) := ⟨(y, c), by simp, hc⟩

section Bounded

variable {q B : ℝ} (hb : Bounds E 1 q B) (hq : 1 * q < 1)

include hb hq

lemma Wg_abs (σ : E.Strategy) (h : E.History) :
    |Wg E σ h| ≤ ∑' t : ℕ, B * (1 * q) ^ t := cont_abs_le E hb hq _ _ h

lemma bound_nonneg : 0 ≤ ∑' t : ℕ, B * (1 * q) ^ t :=
  tsum_nonneg (fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg zero_le_one hb.hq) _))

lemma Qg_abs (σ : E.Strategy) (h : E.History) (c : E.C) :
    |Qg E σ h c| ≤ B + 1 * (q * ∑' t : ℕ, B * (1 * q) ^ t) :=
  bell_abs E hb (σ.short h) (Wg E σ) h _ (bound_nonneg hb hq) (Wg_abs hb hq σ) c

lemma bellman_gen (σ : E.Strategy) (h : E.History) :
    Wg E σ h = ∑' c, (σ.long h c).toReal * Qg E σ h c :=
  cont_eq E hb hq σ.long σ.short h

lemma one_shot_gen (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h)
    (h : E.History) (c : E.C) : Qg E σ h c ≤ Wg E σ h := by
  classical
  let τ : E.History → PMF E.C := fun g => if g = h then PMF.pure c else σ.long g
  have hext : ∀ y, E.contValue 1 τ σ.short (h ++ [(y, c)]) = Wg E σ (h ++ [(y, c)]) := by
    intro y
    unfold Wg
    apply cont_congr_ext
    intro g
    have : h ++ [(y, c)] ++ g ≠ h := by
      intro e; have := congrArg List.length e; simp at this
    simp [τ, this]
  have h1 := hseq h τ
  rw [cont_eq E hb hq τ σ.short h] at h1
  have hτ : τ h = PMF.pure c := by simp [τ]
  rw [hτ, w_pure] at h1
  unfold Qg
  have e : ∑ y, E.survSig (σ.short h) c y * E.contValue 1 τ σ.short (h ++ [(y, c)]) =
      ∑ y, E.survSig (σ.short h) c y * Wg E σ (h ++ [(y, c)]) :=
    Finset.sum_congr rfl (fun y _ => by rw [hext y])
  rw [e] at h1
  exact h1

lemma pos_eq (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h)
    (h : E.History) (c : E.C) (hpos : 0 < (σ.long h c).toReal) : Qg E σ h c = Wg E σ h := by
  set K := B + 1 * (q * ∑' t : ℕ, B * (1 * q) ^ t)
  have hQ := Qg_abs hb hq σ h
  have hW := Wg_abs hb hq σ h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hQ c)
  set Wh := Wg E σ h
  have hs : Summable (fun c' => (σ.long h c').toReal * (Wh - Qg E σ h c')) :=
    w_summable _ _ (|Wh| + K) (fun c' => (abs_sub _ _).trans (by linarith [hQ c']))
  have hsum : ∑' c', (σ.long h c').toReal * (Wh - Qg E σ h c') = 0 := by
    have e1 : ∀ c', (σ.long h c').toReal * (Wh - Qg E σ h c') =
        (σ.long h c').toReal * Wh - (σ.long h c').toReal * Qg E σ h c' := fun c' => by ring
    rw [tsum_congr e1, Summable.tsum_sub (w_summable _ _ |Wh| (fun _ => le_rfl))
      (w_summable _ _ K hQ), w_const, ← bellman_gen hb hq σ h]
    ring
  have hnn : ∀ c', 0 ≤ (σ.long h c').toReal * (Wh - Qg E σ h c') := fun c' =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (one_shot_gen hb hq σ hseq h c'))
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 (hsum ▸ hs.hasSum)
  have := congrFun hz c
  simp only [Pi.zero_apply] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

end Bounded

section Markov

variable {cstar : E.C} {p : ℝ} {σ : E.Strategy} {μ : E.History → ℝ}

lemma mu_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {h : E.History}
    (hr : Rev E cstar h) : μ h = 1 :=
  belief_one E cstar p hp σ μ hm.1.2.2.2.2 h hr

lemma strat_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') :
    σ.long g = σ.long g' ∧ σ.short g = σ.short g' :=
  hm.2 _ _ (by rw [mu_rev hp hm hg, mu_rev hp hm hg'])

lemma W_rev_const (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') : Wg E σ g = Wg E σ g' := by
  unfold Wg
  exact cont_shift E 1 _ _ _ _ g g'
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).1)
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).2)

end Markov

end

end ReputationExit.ValueAux

-- ===== part L3C =====


namespace ReputationExit.TopAux

open MeasureTheory Filter Topology

noncomputable section

lemma int_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (g : X → ℝ) (hg : Continuous g) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable μ

/-- Joint continuity of `z ↦ ∫ F z d(m z)` for a continuous family of integrands on a compact
space and a weakly continuous family of probability measures. -/
lemma cont_int {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (m : Z → ProbabilityMeasure X) (hm : Continuous m) (F : Z → X → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z => ∫ x, F z x ∂(m z : Measure X)) := by
  have hFz : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  rw [continuous_iff_continuousAt]
  intro z0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Fc : C(Z, C(X, ℝ)) := ContinuousMap.curry ⟨Function.uncurry F, hF⟩
  have hu := (ContinuousMap.tendsto_iff_tendstoUniformly).1 (Fc.continuous.tendsto z0)
  rw [Metric.tendstoUniformly_iff] at hu
  have h1 := hu (ε / 2) (by linarith)
  let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨F z0, hFz z0⟩
  have hw : Continuous (fun z => ∫ x, g x ∂(m z : Measure X)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hm
  have h2 := Metric.tendsto_nhds.1 (hw.tendsto z0) (ε / 2) (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Fc, ContinuousMap.curry_apply, ContinuousMap.coe_mk, Function.uncurry_apply_pair]
    at hz1
  have hg : ∀ x, g x = F z0 x := fun x => rfl
  simp only [hg] at hz2
  rw [Real.dist_eq] at hz2 ⊢
  have hint : ∀ z', Integrable (F z') (m z : Measure X) := fun z' =>
    int_of_cont _ (hFz z') _
  have hdiff : |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z : Measure X)| ≤ ε / 2 := by
    rw [← integral_sub (hint z) (hint z0)]
    have := norm_integral_le_of_norm_le_const (μ := (m z : Measure X))
      (f := fun x => F z x - F z0 x) (C := ε / 2)
      (Filter.Eventually.of_forall (fun x => by
        have := hz1 x
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs, abs_sub_comm]; exact this.le))
    simpa using this
  calc |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z0 : Measure X)|
      ≤ |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z : Measure X)| +
        |∫ x, F z0 x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z0 : Measure X)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end

end ReputationExit.TopAux

-- ===== part L3D =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]

/-- The product law as a probability measure. -/
def pm (α : MixedProfile A) : ProbabilityMeasure (∀ i, A i) := ProbabilityMeasure.pi α

omit [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)]
  [∀ i, BorelSpace (A i)] in
lemma pm_coe (α : MixedProfile A) : (pm α : Measure (∀ i, A i)) = profileMeasure α := rfl

lemma pm_cont : Continuous (pm (A := A)) := ProbabilityMeasure.continuous_pi

instance (α : MixedProfile A) : IsProbabilityMeasure (profileMeasure α) := by
  rw [← pm_coe]; infer_instance

lemma expect_cont (g : (∀ i, A i) → ℝ) (hg : Continuous g) :
    Continuous (fun α : MixedProfile A => StageGame.expect α g) := by
  have := cont_int (Z := MixedProfile A) pm pm_cont (fun _ a => g a)
    (hg.comp continuous_snd)
  simpa [StageGame.expect, pm_coe] using this

lemma int_cont (α : MixedProfile A) (g : (∀ i, A i) → ℝ) (hg : Continuous g) :
    Integrable g (profileMeasure α) := int_of_cont g hg _

lemma int_pos (α : MixedProfile A) (g : (∀ i, A i) → ℝ) (hg : Continuous g)
    (hpos : ∀ a, 0 < g a) : 0 < StageGame.expect α g := by
  have hne : Nonempty (∀ i, A i) := by
    by_contra hc; rw [not_nonempty_iff] at hc
    have := measure_univ (μ := profileMeasure α)
    rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨a0, -, ha0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have : StageGame.expect α (fun _ => g a0) ≤ StageGame.expect α g :=
    integral_mono (integrable_const _) (int_cont α g hg) (fun a => ha0 (Set.mem_univ a))
  have e : StageGame.expect α (fun _ => g a0) = g a0 := by simp [StageGame.expect]
  rw [e] at this; linarith [hpos a0]

lemma int_lt (α : MixedProfile A) (g₁ g₂ : (∀ i, A i) → ℝ) (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (hlt : ∀ a, g₁ a < g₂ a) :
    StageGame.expect α g₁ < StageGame.expect α g₂ := by
  have := int_pos α (fun a => g₂ a - g₁ a) (h₂.sub h₁) (fun a => sub_pos.2 (hlt a))
  unfold StageGame.expect at this ⊢
  rw [integral_sub (int_cont α _ h₂) (int_cont α _ h₁)] at this
  linarith

/-- Unpacked standing assumptions. -/
structure SA (G : StageGame n A Y) (ξ Bv : ℝ) : Prop where
  hξ : 0 < ξ
  hξ1 : ξ < 1
  hBv : 0 ≤ Bv
  hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2
  hv : Continuous fun x : (∀ j, A j) × G.C => G.v x.1 x.2
  hvb : ∀ a, ∀ c ∈ G.C, |G.v a c| ≤ Bv
  hv0 : ∀ a, ∀ c ∈ G.C, 0 ≤ G.v a c
  hρ0 : ∀ a, ∀ c ∈ G.C, ∀ y, 0 ≤ G.ρ a c y
  hρm : ∀ c ∈ G.C, ∀ y, Measurable fun a => G.ρ a c y
  hρ1 : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1
  hf : Continuous fun x : (∀ j, A j) × G.C => G.f x.1 x.2
  hfpos : ∀ a, ∀ c ∈ G.C, 0 < G.f a c
  hfle : ∀ a, ∀ c ∈ G.C, G.f a c ≤ 1 - ξ

lemma sa_of (G : StageGame n A Y) (hG : G.Standing) [Nonempty (∀ i, A i)] :
    ∃ ξ Bv, SA G ξ Bv := by
  obtain ⟨⟨-, hu, -, hv, ⟨Bv, hvb⟩, hv0, hρ0, hρm⟩, hρ1, ξ, hξ, hf, hfb⟩ := hG
  have a0 : ∀ i, A i := Classical.arbitrary _
  have hξ1 : ξ < 1 := by
    have := hfb a0 0 G.zero_mem; linarith [this.1, this.2]
  exact ⟨ξ, Bv, ⟨hξ, hξ1, (abs_nonneg _).trans (hvb a0 0 G.zero_mem), hu, hv, hvb, hv0, hρ0,
    hρm, hρ1, hf, fun a c hc => (hfb a c hc).1, fun a c hc => (hfb a c hc).2⟩⟩

variable {G : StageGame n A Y} {ξ Bv : ℝ}

lemma f_cont (h : SA G ξ Bv) (c : G.C) : Continuous fun a : (∀ i, A i) => G.f a c :=
  h.hf.comp (Continuous.prodMk_left c)

lemma v_cont (h : SA G ξ Bv) (c : G.C) : Continuous fun a : (∀ i, A i) => G.v a c :=
  h.hv.comp (Continuous.prodMk_left c)

lemma fρ_int (h : SA G ξ Bv) (α : MixedProfile A) (c : G.C) (y : Y) :
    Integrable (fun a => G.f a c * G.ρ a c y) (profileMeasure α) := by
  refine Integrable.of_bound (((f_cont h c).measurable.mul (h.hρm c c.2 y)).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall (fun a => ?_))
  have h1 := h.hfpos a c c.2; have h2 := h.hfle a c c.2
  have h3 := h.hρ0 a c c.2 y
  have h4 : G.ρ a c y ≤ 1 := by
    have := h.hρ1 a c c.2
    rw [← this]
    exact Finset.single_le_sum (fun y' _ => h.hρ0 a c c.2 y') (Finset.mem_univ y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.le h3)]
  nlinarith [h.hξ]

lemma surv_eq_sum (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c = ∑ y, G.toEnv.survSig α c y := by
  show StageGame.expect α (fun a => G.f a c) = ∑ y, StageGame.expect α (fun a => G.f a c * G.ρ a c y)
  unfold StageGame.expect
  rw [← integral_finsetSum _ (fun y _ => fρ_int h α c y)]
  congr 1; funext a
  rw [← Finset.mul_sum, h.hρ1 a c c.2, mul_one]

lemma surv_le (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c ≤ 1 - ξ := by
  show StageGame.expect α (fun a => G.f a c) ≤ 1 - ξ
  have := integral_mono (μ := profileMeasure α) (int_cont α _ (f_cont h c))
    (integrable_const (1 - ξ)) (fun a => h.hfle a c c.2)
  simpa [StageGame.expect] using this

lemma surv_pos (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 < G.toEnv.surv α c :=
  int_pos α _ (f_cont h c) (fun a => h.hfpos a c c.2)

lemma pay_nonneg (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 ≤ G.toEnv.pay α c :=
  integral_nonneg (fun a => mul_nonneg (h.hfpos a c c.2).le (h.hv0 a c c.2))

lemma pay_abs (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    |G.toEnv.pay α c| ≤ Bv := by
  show |∫ a, G.f a c * G.v a c ∂(profileMeasure α)| ≤ Bv
  have := norm_integral_le_of_norm_le_const (μ := profileMeasure α)
    (f := fun a => G.f a c * G.v a c) (C := Bv) (Filter.Eventually.of_forall (fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.hfpos a c c.2)]
      have := h.hvb a c c.2
      have := h.hfle a c c.2
      have := h.hξ
      nlinarith [abs_nonneg (G.v a c), h.hfpos a c c.2]))
  simpa using this

lemma bounds (h : SA G ξ Bv) : Bounds G.toEnv 1 (1 - ξ) Bv where
  hδ := zero_le_one
  hq := by linarith [h.hξ1]
  hB := h.hBv
  hss r c y := integral_nonneg (fun a => mul_nonneg (h.hfpos a c c.2).le (h.hρ0 a c c.2 y))
  hsum r c := by rw [← surv_eq_sum h]; exact surv_le h r c
  hpay r c := pay_abs h r c

lemma hdq (h : SA G ξ Bv) : 1 * (1 - ξ) < 1 := by linarith [h.hξ]

lemma surv_lt_one (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c < 1 := by linarith [surv_le h α c, h.hξ]

end

end ReputationExit.L3

-- ===== part L3E =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

lemma mixBelief_apply' {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin]

lemma mixBelief_one {C : Set ℝ} (τ : PMF C) (c : C) : mixBelief 1 τ c = τ := by
  ext x; rw [mixBelief_apply']; simp [clip01]

lemma supp_single {C : Type*} (τ : PMF C) (c0 : C) (h : ∀ c, c ≠ c0 → τ c = 0) :
    τ.support = {c0} := by
  apply Set.Subset.antisymm
  · intro c hc; by_contra hne; exact hc (h c hne)
  · intro c hc
    rw [Set.mem_singleton_iff] at hc; subst hc
    obtain ⟨d, hd⟩ := τ.support_nonempty
    by_contra hne
    have : d = c := by by_contra hdc; exact hd (h d hdc)
    exact hne (this ▸ hd)

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

/-- `Q` at a history whose children all have value `w`. -/
lemma Q_const (h : SA G ξ Bv) (σ : G.toEnv.Strategy) (g : G.toEnv.History) (c : G.toEnv.C)
    (w : ℝ) (hw : ∀ y, Wg G.toEnv σ (g ++ [(y, c)]) = w) :
    Qg G.toEnv σ g c = StageGame.expect (σ.short g) (fun a => G.f a c * (G.v a c + w)) := by
  unfold Qg
  simp only [hw, one_mul]
  rw [← Finset.sum_mul, ← surv_eq_sum h]
  show StageGame.expect (σ.short g) (fun a => G.f a c * G.v a c) +
    StageGame.expect (σ.short g) (fun a => G.f a c) * w = _
  unfold StageGame.expect
  have e : (fun a => G.f a c * (G.v a c + w)) = fun a => G.f a c * G.v a c + G.f a c * w := by
    funext a; ring
  rw [e, integral_add (f := fun a => G.f a c * G.v a c) (g := fun a => G.f a c * w)
    (int_cont _ _ ((f_cont h c).mul (v_cont h c)))
    ((int_cont _ _ (f_cont h c)).mul_const w), integral_mul_const]

lemma A1_strict (hA1 : G.Assumption1) (a : ∀ i, A i) (m : ℝ) (hm : 0 ≤ m) (c : G.C)
    (hc : (c : ℝ) ≠ 0) :
    G.f a c * (G.v a c + m) < G.f a 0 * (G.v a 0 + m) := by
  have h1 := (hA1 a m hm).1
  have h0 : (0 : ℝ) ∈ {c ∈ G.C | ∀ d ∈ G.C, G.f a d * (G.v a d + m) ≤ G.f a c * (G.v a c + m)} := by
    rw [h1]; rfl
  have hcn : (c : ℝ) ∉ {c ∈ G.C | ∀ d ∈ G.C, G.f a d * (G.v a d + m) ≤ G.f a c * (G.v a c + m)} := by
    rw [h1]; exact hc
  simp only [Set.mem_setOf_eq, not_and, not_forall, not_le] at hcn h0
  obtain ⟨d, hd, hlt⟩ := hcn c.2
  exact lt_of_lt_of_le hlt (h0.2 d hd)

variable {cstar : G.toEnv.C} {p : ℝ} {σ : G.toEnv.Strategy} {μ : G.toEnv.History → ℝ}

lemma W_nonneg (h : SA G ξ Bv) (σ : G.toEnv.Strategy) (g : G.toEnv.History) :
    0 ≤ Wg G.toEnv σ g :=
  cont_nonneg G.toEnv (bounds h) (hdq h) (pay_nonneg h) _ _ _

/-- After a revealing history the rational type plays `0`. -/
lemma long_rev (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) (c : G.toEnv.C) (hc : c ≠ G.toEnv.zero) : σ.long g c = 0 := by
  have hseq := hm.1.2.1
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv σ (g ++ [(y, d)]) = Wg G.toEnv σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq (bounds h) (hdq h) σ hseq g c hpos
  have e2 := one_shot_gen (bounds h) (hdq h) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c)] at e1
  rw [Q_const h σ g _ _ (hw _)] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + Wg G.toEnv σ g))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + Wg G.toEnv σ g))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (W_nonneg h σ g) c hc')
  have : (G.toEnv.zero : ℝ) = 0 := rfl
  simp only [this] at hlt e2
  linarith

lemma nash_rev (hp : 0 < p) (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ)
    {g : G.toEnv.History} (hg : Rev G.toEnv cstar g) (hl : σ.long g = PMF.pure G.toEnv.zero) :
    σ.short g ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := by
  have := hm.1.2.2.1 g
  rwa [mu_rev hp hm hg, mixBelief_one, hl] at this

lemma long_rev_pure (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : σ.long g = PMF.pure G.toEnv.zero := by
  ext c
  by_cases hc : c = G.toEnv.zero
  · subst hc
    rw [PMF.pure_apply, if_pos rfl]
    have hs := supp_single (σ.long g) G.toEnv.zero (long_rev h hA1 hp hm hg)
    have := (σ.long g).tsum_coe
    rw [tsum_eq_single G.toEnv.zero (fun c hc => long_rev h hA1 hp hm hg c hc)] at this
    exact this
  · rw [long_rev h hA1 hp hm hg c hc, PMF.pure_apply, if_neg hc]

/-- Repeated value bound. -/
lemma rv_le (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.repeatedValue 1 α c ≤ Bv / ξ := by
  unfold Env.repeatedValue
  have h1 := surv_le h α c
  have h2 := pay_abs h α c
  have hξ := h.hξ
  rw [div_le_div_iff₀ (by linarith) hξ]
  have := (abs_le.1 h2).2
  nlinarith [pay_nonneg h α c]

lemma rv_nonneg (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 ≤ G.toEnv.repeatedValue 1 α c := by
  unfold Env.repeatedValue
  exact div_nonneg (pay_nonneg h α c) (by linarith [surv_lt_one h α c])

lemma rv_bdd_above (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddAbove ((fun r => G.toEnv.repeatedValue 1 r c) '' S) :=
  ⟨Bv / ξ, by rintro _ ⟨r, -, rfl⟩; exact rv_le h r c⟩

lemma rv_bdd_below (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddBelow ((fun r => G.toEnv.repeatedValue 1 r c) '' S) :=
  ⟨0, by rintro _ ⟨r, -, rfl⟩; exact rv_nonneg h r c⟩

/-- The value after a revealing history is at most `\bar V_0`. -/
lemma W_rev_le (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : Wg G.toEnv σ g ≤ G.toEnv.upperStatic 1 := by
  have hseq := hm.1.2.1
  have hl := long_rev_pure h hA1 hp hm hg
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv σ (g ++ [(y, d)]) = Wg G.toEnv σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  have e := bellman_gen (bounds h) (hdq h) σ g
  rw [hl, w_pure] at e
  unfold Qg at e
  simp only [hw, one_mul] at e
  rw [← Finset.sum_mul, ← surv_eq_sum h] at e
  have hrv : G.toEnv.repeatedValue 1 (σ.short g) G.toEnv.zero = Wg G.toEnv σ g := by
    unfold Env.repeatedValue
    have := surv_lt_one h (σ.short g) G.toEnv.zero
    rw [div_eq_iff (by linarith)]; linarith
  rw [← hrv]
  exact le_csSup (rv_bdd_above h _ _) ⟨σ.short g, nash_rev hp hm hg hl, rfl⟩

end

end ReputationExit.L3

-- ===== part L3F =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

lemma lowerResp_le (h : SA G ξ Bv) (d : G.toEnv.C) : G.toEnv.lowerResp 1 d ≤ Bv / ξ := by
  unfold Env.lowerResp
  rcases Set.eq_empty_or_nonempty (G.toEnv.resp (PMF.pure d)) with he | ⟨r, hr⟩
  · rw [he, Set.image_empty, Real.sInf_empty]; exact div_nonneg h.hBv h.hξ.le
  · exact (csInf_le (rv_bdd_below h d _) ⟨r, hr, rfl⟩).trans (rv_le h r d)

lemma Vstar_eq (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) :
    G.toEnv.lowerStackelberg 1 = G.toEnv.lowerResp 1 cstar := by
  unfold Env.lowerStackelberg
  apply le_antisymm
  · exact csSup_le ⟨_, cstar, rfl⟩ (by rintro _ ⟨d, rfl⟩; exact hcs d)
  · exact le_csSup ⟨Bv / ξ, by rintro _ ⟨d, rfl⟩; exact lowerResp_le h d⟩ ⟨cstar, rfl⟩

lemma rv_ge_Vstar (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) (r : MixedProfile A)
    (hr : r ∈ G.toEnv.resp (PMF.pure cstar)) :
    G.toEnv.lowerStackelberg 1 ≤ G.toEnv.repeatedValue 1 r cstar := by
  rw [Vstar_eq h hcs]
  exact csInf_le (rv_bdd_below h cstar _) ⟨r, hr, rfl⟩

lemma binary_zero_zero {C : Set ℝ} (β : ℝ) (z : C) : mixTwo β z z = PMF.pure z := by
  unfold mixTwo
  ext x
  rw [PMF.map_apply]
  simp only [ite_self]
  rw [tsum_fintype, Fintype.sum_bool]
  by_cases hx : x = z
  · subst hx
    have := (coin β).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    simpa using this
  · simp [hx]

variable {cstar : G.toEnv.C} {p : ℝ} {σ : G.toEnv.Strategy} {μ : G.toEnv.History → ℝ}

/-- `c* ≠ 0` under strict IC, as soon as some revealing history exists. -/
lemma cstar_ne_zero (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ)
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    {g : G.toEnv.History} (hg : Rev G.toEnv cstar g) : cstar ≠ G.toEnv.zero := by
  intro hz
  have hl := long_rev_pure h hA1 hp hm hg
  set r := σ.short g
  have hr : r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := nash_rev hp hm hg hl
  have hr' : r ∈ G.toEnv.resp (G.toEnv.binary 0 cstar) := by
    unfold Env.binary; rw [hz, binary_zero_zero]; exact hr
  have hic := hIC 0 ⟨le_rfl, zero_le_one⟩ r hr'
  rw [hz] at hic
  have hpos := surv_pos h r G.toEnv.zero
  have h1 : G.toEnv.repeatedValue 1 r G.toEnv.zero ≤ G.toEnv.upperStatic 1 :=
    le_csSup (rv_bdd_above h _ _) ⟨r, hr, rfl⟩
  have h2 : G.toEnv.lowerStackelberg 1 ≤ G.toEnv.repeatedValue 1 r G.toEnv.zero := by
    have := rv_ge_Vstar h hcs r (hz ▸ hr); rwa [hz] at this
  nlinarith

/-- Lemma 2 under `c* ≠ 0`: no action outside `{0, c*}` is ever played. -/
lemma long_other (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) (hz : cstar ≠ G.toEnv.zero)
    (g : G.toEnv.History) (c : G.toEnv.C) (hc0 : c ≠ G.toEnv.zero) (hcs : c ≠ cstar) :
    σ.long g c = 0 := by
  have hseq := hm.1.2.1
  have hYne : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have : Nonempty (∀ i, A i) := by
      by_contra hc; rw [not_nonempty_iff] at hc
      have := measure_univ (μ := profileMeasure (σ.short []))
      rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨a⟩ := this
    have := h.hρ1 a 0 G.zero_mem
    simp at this
  obtain ⟨y0⟩ := hYne
  have hR : Rev G.toEnv cstar (g ++ [(y0, G.toEnv.zero)]) := Rev_snoc g y0 (Ne.symm hz)
  set w := Wg G.toEnv σ (g ++ [(y0, G.toEnv.zero)])
  have hw : ∀ (d : G.toEnv.C), d ≠ cstar → ∀ y, Wg G.toEnv σ (g ++ [(y, d)]) = w :=
    fun d hd y => W_rev_const hp hm (Rev_snoc g y hd) hR
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq (bounds h) (hdq h) σ hseq g c hpos
  have e2 := one_shot_gen (bounds h) (hdq h) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c hcs)] at e1
  rw [Q_const h σ g _ _ (hw _ (Ne.symm hz))] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc0 (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + w))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + w))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (W_nonneg h σ _) c hc')
  linarith

/-! ## Beliefs at clean histories -/

def Clean (cstar : G.toEnv.C) (g : G.toEnv.History) : Prop := ∀ x ∈ g, x.2 = cstar

lemma clean_lik (cstar : G.toEnv.C) {g : G.toEnv.History} (hc : Clean cstar g) :
    G.toEnv.actionLik (Env.committed cstar) g = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := hc _ (List.get_mem g s)
  rw [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tendsto (τn : ℕ → G.toEnv.History → PMF G.toEnv.C) (τ : G.toEnv.History → PMF G.toEnv.C)
    (hτ : ∀ h c, Tendsto (fun n => (τn n h c).toReal) atTop (𝓝 (τ h c).toReal))
    (g : G.toEnv.History) :
    Tendsto (fun n => G.toEnv.actionLik (τn n) g) atTop (𝓝 (G.toEnv.actionLik τ g)) := by
  unfold Env.actionLik
  exact tendsto_finsetProd _ (fun s _ => hτ _ _)

lemma lik_nonneg (τ : G.toEnv.History → PMF G.toEnv.C) (g : G.toEnv.History) :
    0 ≤ G.toEnv.actionLik τ g :=
  Finset.prod_nonneg (fun s _ => ENNReal.toReal_nonneg)

lemma lik_le_one (τ : G.toEnv.History → PMF G.toEnv.C) (g : G.toEnv.History) :
    G.toEnv.actionLik τ g ≤ 1 :=
  Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg)
    (fun s _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _))

lemma mu_clean (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hse : G.toEnv.IsSequentialEquilibrium cstar 1 p σ μ) {g : G.toEnv.History}
    (hc : Clean cstar g) :
    μ g = p * G.toEnv.actionLik σ.long g / (p * G.toEnv.actionLik σ.long g + (1 - p)) := by
  obtain ⟨τn, -, hτ, hlim⟩ := hse.2.2.2.2
  have hL := lik_tendsto τn σ.long hτ g
  have hden : p * G.toEnv.actionLik σ.long g + (1 - p) ≠ 0 := by
    have := lik_nonneg σ.long g; nlinarith [hp.1, hp.2]
  have h2 : Tendsto (fun n => G.toEnv.actionPosterior p (τn n) cstar g) atTop
      (𝓝 (p * G.toEnv.actionLik σ.long g / (p * G.toEnv.actionLik σ.long g + (1 - p)))) := by
    unfold Env.actionPosterior
    simp only [clean_lik cstar hc, mul_one]
    exact (hL.const_mul p).div ((hL.const_mul p).add_const _) hden
  exact tendsto_nhds_unique (hlim g) h2

lemma mu_one_p (hse : G.toEnv.IsSequentialEquilibrium cstar 1 1 σ μ) (g : G.toEnv.History) :
    μ g = 1 := by
  obtain ⟨τn, hpos, -, hlim⟩ := hse.2.2.2.2
  have hc : ∀ n, G.toEnv.actionPosterior 1 (τn n) cstar g = 1 := by
    intro n
    unfold Env.actionPosterior
    have : 0 < G.toEnv.actionLik (τn n) g := by
      unfold Env.actionLik
      exact Finset.prod_pos (fun s _ => ENNReal.toReal_pos (hpos n _ _).ne' (PMF.apply_ne_top _ _))
    simp only [sub_self, zero_mul, add_zero, one_mul]
    exact div_self this.ne'
  have := hlim g
  simp only [hc] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

end

end ReputationExit.L3

-- ===== part L3G =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

lemma clip_cont : Continuous clip01 := continuous_const.max (continuous_const.min continuous_id)

lemma clip_nonneg' (β : ℝ) : 0 ≤ clip01 β := le_max_left _ _
lemma clip_le_one' (β : ℝ) : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma mixTwo_apply {C : Set ℝ} (β : ℝ) (c d : C) (x : C) :
    mixTwo β c d x = (if x = c then ENNReal.ofReal (clip01 β) else 0) +
      (if x = d then ENNReal.ofReal (1 - clip01 β) else 0) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin]

lemma mixTwo_one {C : Set ℝ} (c d : C) (hcd : c ≠ d) : mixTwo 1 c d = PMF.pure c := by
  ext x
  rw [mixTwo_apply, PMF.pure_apply]
  have : clip01 1 = 1 := by simp [clip01]
  rw [this]
  by_cases hx : x = c
  · subst hx; simp [hcd]
  · simp [hx]

lemma mix_tsum {C : Set ℝ} (β : ℝ) (c d : C) (hcd : c ≠ d) (F : C → ℝ) :
    ∑' x, (mixTwo β c d x).toReal * F x = clip01 β * F c + (1 - clip01 β) * F d := by
  rw [tsum_eq_sum (s := {c, d})]
  · rw [Finset.sum_pair hcd, mixTwo_apply, mixTwo_apply]
    simp only [if_true, if_neg hcd, if_neg (Ne.symm hcd), add_zero, zero_add]
    rw [ENNReal.toReal_ofReal (clip_nonneg' β),
      ENNReal.toReal_ofReal (by linarith [clip_le_one' β])]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [mixTwo_apply, if_neg hx.1, if_neg hx.2, add_zero, ENNReal.toReal_zero, zero_mul]

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

/-- `∫ u_i(b, a_{-i}, c) dα`. -/
def Ipay (G : StageGame n A Y) (i : Fin n) (c : ℝ) (r : MixedProfile A) (b : A i) : ℝ :=
  ∫ a, G.u i (Function.update a i b) c ∂(profileMeasure r)

lemma Ipay_cont (h : SA G ξ Bv) (i : Fin n) (c : G.C) :
    Continuous (fun z : MixedProfile A × A i => Ipay G i c z.1 z.2) := by
  have h1 : Continuous (fun x : (MixedProfile A × A i) × (∀ j, A j) =>
      ((Function.update x.2 i x.1.2, c) : (∀ j, A j) × G.C)) :=
    ((continuous_update i).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
      continuous_const
  have hF : Continuous (Function.uncurry (fun (z : MixedProfile A × A i) (a : ∀ j, A j) =>
      G.u i (Function.update a i z.2) c)) := (h.hu i).comp h1
  have := cont_int (fun z : MixedProfile A × A i => pm z.1) (pm_cont.comp continuous_fst) _ hF
  simpa [Ipay, pm_coe] using this

lemma dev_binary {cs : G.toEnv.C} (hz : cs ≠ G.toEnv.zero) (β : ℝ) (i : Fin n)
    (r : MixedProfile A) (b : A i) :
    G.devPayoff i r (G.toEnv.binary β cs) b =
      clip01 β * Ipay G i cs r b + (1 - clip01 β) * Ipay G i 0 r b :=
  mix_tsum β cs G.toEnv.zero hz (fun c : G.C => Ipay G i c r b)

variable {cs : G.toEnv.C}

/-- `D(β, α, b)`: deviation payoff against `β c* + (1-β) 0`. -/
def Dv (G : StageGame n A Y) (cs : G.toEnv.C) (i : Fin n) (z : ℝ × MixedProfile A) (b : A i) :
    ℝ := G.devPayoff i z.2 (G.toEnv.binary z.1 cs) b

lemma Dv_cont (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) (i : Fin n) :
    Continuous (Function.uncurry (Dv G cs i)) := by
  have e : Function.uncurry (Dv G cs i) = fun x : (ℝ × MixedProfile A) × A i =>
      clip01 x.1.1 * Ipay G i cs x.1.2 x.2 + (1 - clip01 x.1.1) * Ipay G i 0 x.1.2 x.2 := by
    funext x; exact dev_binary hz x.1.1 i x.1.2 x.2
  rw [e]
  have hI1 := (Ipay_cont h i cs).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous fun x : (ℝ × MixedProfile A) × A i => (x.1.2, x.2))
  have hI0 := (Ipay_cont h i G.toEnv.zero).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous fun x : (ℝ × MixedProfile A) × A i => (x.1.2, x.2))
  have hc := clip_cont.comp (continuous_fst.comp continuous_fst :
    Continuous fun x : (ℝ × MixedProfile A) × A i => x.1.1)
  exact (hc.mul hI1).add ((continuous_const.sub hc).mul hI0)

lemma Dv_cont_z (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) (i : Fin n) (z : ℝ × MixedProfile A) :
    Continuous (Dv G cs i z) :=
  ((Dv_cont h hz i).comp (Continuous.prodMk_right z)).congr
    (fun b => Function.uncurry_apply_pair (Dv G cs i) z b)

def Mv (G : StageGame n A Y) (cs : G.toEnv.C) (i : Fin n) (z : ℝ × MixedProfile A) : ℝ :=
  sSup ((Dv G cs i z) '' Set.univ)

lemma Mv_cont (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) (i : Fin n) :
    Continuous (Mv G cs i) :=
  isCompact_univ.continuous_sSup (Dv_cont h hz i)

lemma Dv_le_Mv (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) (i : Fin n) (z : ℝ × MixedProfile A)
    (b : A i) : Dv G cs i z b ≤ Mv G cs i z :=
  le_csSup ((isCompact_univ.image (Dv_cont_z h hz i z)).bddAbove) ⟨b, trivial, rfl⟩

def Phi (G : StageGame n A Y) (cs : G.toEnv.C) (i : Fin n) (z : ℝ × MixedProfile A) : ℝ :=
  ∫ b, (Mv G cs i z - Dv G cs i z b) ∂(z.2 i : Measure (A i))

lemma Phi_cont (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) (i : Fin n) :
    Continuous (Phi G cs i) := by
  have hm : Continuous (fun z : ℝ × MixedProfile A => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hF : Continuous (Function.uncurry
      (fun (z : ℝ × MixedProfile A) (b : A i) => Mv G cs i z - Dv G cs i z b)) :=
    ((Mv_cont h hz i).comp continuous_fst).sub (Dv_cont h hz i)
  exact cont_int (fun z : ℝ × MixedProfile A => z.2 i) hm _ hF

lemma nash_iff_Phi (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)]
    (z : ℝ × MixedProfile A) :
    z.2 ∈ G.toEnv.resp (G.toEnv.binary z.1 cs) ↔ ∀ i, Phi G cs i z = 0 := by
  rw [show G.toEnv.resp = G.nash from rfl]
  refine forall_congr' (fun i => ?_)
  set ψ : A i → ℝ := fun b => Mv G cs i z - Dv G cs i z b with hψ
  have hDc : Continuous (Dv G cs i z) := Dv_cont_z h hz i z
  have hψc : Continuous ψ := continuous_const.sub hDc
  have hψ0 : 0 ≤ ψ := fun b => sub_nonneg.2 (Dv_le_Mv h hz i z b)
  have hBR : G.bestReplies i z.2 (G.toEnv.binary z.1 cs) = {b | ψ b = 0} := by
    ext b
    show (∀ b', Dv G cs i z b' ≤ Dv G cs i z b) ↔ ψ b = 0
    constructor
    · intro hb
      have : Mv G cs i z ≤ Dv G cs i z b :=
        csSup_le (Set.image_nonempty.2 Set.univ_nonempty) (by rintro _ ⟨b', -, rfl⟩; exact hb b')
      have := Dv_le_Mv h hz i z b
      simp only [hψ]; linarith
    · intro hb b'
      have := Dv_le_Mv h hz i z b'
      simp only [hψ] at hb; linarith
  have hclosed : IsClosed {b | ψ b = 0} := isClosed_eq hψc continuous_const
  rw [hBR]
  constructor
  · intro hs
    have hae : {b | ψ b = 0} ∈ ae (z.2 i : Measure (A i)) :=
      Filter.mem_of_superset Measure.support_mem_ae hs
    exact integral_eq_zero_of_ae (Filter.mem_of_superset hae (fun b hb => hb))
  · intro hP
    have hint : Integrable ψ (z.2 i : Measure (A i)) := int_of_cont ψ hψc _
    have := (integral_eq_zero_iff_of_nonneg hψ0 hint).1 hP
    exact Measure.support_subset_of_isClosed hclosed this

/-- The graph of `β ↦ N(β c*)` over `[0,1]`. -/
def Sset (G : StageGame n A Y) (cs : G.toEnv.C) : Set (ℝ × MixedProfile A) :=
  {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ G.toEnv.resp (G.toEnv.binary z.1 cs)}

lemma Sset_compact (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)] :
    IsCompact (Sset G cs) := by
  have e : Sset G cs = (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩ ⋂ i, {z | Phi G cs i z = 0} := by
    ext z
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [nash_iff_Phi h hz z]
  have hcl : IsClosed (Sset G cs) := by
    rw [e]
    exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_iInter (fun i => isClosed_eq (Phi_cont h hz i) continuous_const))
  exact (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ : Set (MixedProfile A)))).of_isClosed_subset
    hcl (fun z hz' => ⟨hz'.1, trivial⟩)

lemma pay_cont (h : SA G ξ Bv) (c : G.toEnv.C) :
    Continuous (fun r : MixedProfile A => G.toEnv.pay r c) :=
  expect_cont _ ((f_cont h c).mul (v_cont h c))

lemma surv_cont (h : SA G ξ Bv) (c : G.toEnv.C) :
    Continuous (fun r : MixedProfile A => G.toEnv.surv r c) :=
  expect_cont _ (f_cont h c)

lemma rv_cont (h : SA G ξ Bv) (c : G.toEnv.C) :
    Continuous (fun r : MixedProfile A => G.toEnv.repeatedValue 1 r c) := by
  unfold Env.repeatedValue
  exact (pay_cont h c).div (continuous_const.sub (continuous_const.mul (surv_cont h c)))
    (fun r => by have := surv_lt_one h r c; linarith)

/-- Uniform strict incentive compatibility margin. -/
lemma ic_margin (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)]
    (hIC : G.toEnv.StrictIC 1 cs) :
    ∃ ε0 > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cs),
      G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1 + ε0 ≤
        G.toEnv.pay r cs + G.toEnv.surv r cs * G.toEnv.lowerStackelberg 1 := by
  set gap : ℝ × MixedProfile A → ℝ := fun z =>
    (G.toEnv.pay z.2 cs + G.toEnv.surv z.2 cs * G.toEnv.lowerStackelberg 1) -
      (G.toEnv.pay z.2 G.toEnv.zero + G.toEnv.surv z.2 G.toEnv.zero * G.toEnv.upperStatic 1)
  have hgc : Continuous gap :=
    (((pay_cont h cs).add ((surv_cont h cs).mul continuous_const)).sub
      ((pay_cont h _).add ((surv_cont h _).mul continuous_const))).comp continuous_snd
  rcases (Sset G cs).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun β hβ r hr => ?_⟩
    have : (β, r) ∈ Sset G cs := ⟨hβ, hr⟩
    rw [he] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨z0, hz0, hmin⟩ := (Sset_compact h hz).exists_isMinOn hne hgc.continuousOn
    have hpos : 0 < gap z0 := by
      have := hIC z0.1 hz0.1 z0.2 hz0.2
      simp only [gap]; linarith
    refine ⟨gap z0, hpos, fun β hβ r hr => ?_⟩
    have := hmin (show (β, r) ∈ Sset G cs from ⟨hβ, hr⟩)
    simp only [Set.mem_ofPred_eq, gap] at this
    linarith

/-- Upper hemicontinuity at `β = 1`: near-commitment beliefs give nearly `V_*`. -/
lemma near_one (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)]
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cs) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ η0 > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, 1 - η0 ≤ β → ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cs),
      G.toEnv.lowerStackelberg 1 - ε' ≤ G.toEnv.repeatedValue 1 r cs := by
  set S' := Sset G cs ∩ {z | G.toEnv.repeatedValue 1 z.2 cs ≤ G.toEnv.lowerStackelberg 1 - ε'}
  have hcl : IsClosed {z : ℝ × MixedProfile A |
      G.toEnv.repeatedValue 1 z.2 cs ≤ G.toEnv.lowerStackelberg 1 - ε'} :=
    isClosed_le ((rv_cont h cs).comp continuous_snd) continuous_const
  have hcpt : IsCompact S' := (Sset_compact h hz).inter_right hcl
  rcases S'.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun β hβ _ r hr => ?_⟩
    by_contra hc; push Not at hc
    have : (β, r) ∈ S' := ⟨⟨hβ, hr⟩, hc.le⟩
    rw [he] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨z1, hz1, hmax⟩ := hcpt.exists_isMaxOn hne continuous_fst.continuousOn
    have hlt : z1.1 < 1 := by
      rcases lt_or_eq_of_le hz1.1.1.2 with hl | he
      · exact hl
      · exfalso
        have hr := hz1.1.2
        rw [he] at hr
        unfold Env.binary at hr
        rw [mixTwo_one _ _ hz] at hr
        have := rv_ge_Vstar h hcs z1.2 hr
        have := hz1.2
        simp only [Set.mem_ofPred_eq] at this
        linarith
    refine ⟨(1 - z1.1) / 2, by linarith, fun β hβ hb r hr => ?_⟩
    by_contra hc; push Not at hc
    have hmem : (β, r) ∈ S' := ⟨⟨hβ, hr⟩, hc.le⟩
    have := hmax hmem
    simp only [Set.mem_ofPred_eq] at this
    linarith

end

end ReputationExit.L3

-- ===== part NE1 =====


namespace ReputationExit.NE

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux ReputationExit.L3

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)]
    {G : StageGame n A Y}

/-- `∫ u_i(b, a_{-i}, c) dα`. -/
def Ic (G : StageGame n A Y) (i : Fin n) (c : ℝ) (r : MixedProfile A) (b : A i) : ℝ :=
  ∫ a, G.u i (Function.update a i b) c ∂(profileMeasure r)

lemma Ic_cont (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2)
    (i : Fin n) (c : G.C) :
    Continuous (fun z : MixedProfile A × A i => Ic G i c z.1 z.2) := by
  have h1 : Continuous (fun x : (MixedProfile A × A i) × (∀ j, A j) =>
      ((Function.update x.2 i x.1.2, c) : (∀ j, A j) × G.C)) :=
    ((continuous_update i).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
      continuous_const
  have hF : Continuous (Function.uncurry (fun (z : MixedProfile A × A i) (a : ∀ j, A j) =>
      G.u i (Function.update a i z.2) c)) := (hu i).comp h1
  have := cont_int (fun z : MixedProfile A × A i => pm z.1) (pm_cont.comp continuous_fst) _ hF
  simpa [Ic, pm_coe] using this

lemma Ic_abs {B : ℝ} (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (i : Fin n) (c : G.C)
    (r : MixedProfile A) (b : A i) : |Ic G i c r b| ≤ B := by
  unfold Ic
  have := norm_integral_le_of_norm_le_const (μ := profileMeasure r) (C := B)
    (f := fun a => G.u i (Function.update a i b) c)
    (Filter.Eventually.of_forall (fun a => by rw [Real.norm_eq_abs]; exact hb i _ c c.2))
  simpa [Real.norm_eq_abs] using this

lemma dev_eq (γ : PMF G.C) (i : Fin n) (r : MixedProfile A) (b : A i) :
    G.devPayoff i r γ b = ∑' c : G.C, (γ c).toReal * Ic G i c r b := rfl

lemma dev_cont (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) (i : Fin n) :
    Continuous (fun z : MixedProfile A × A i => G.devPayoff i z.1 γ z.2) := by
  simp only [dev_eq]
  refine continuous_tsum (fun c => continuous_const.mul (Ic_cont hu i c))
    ((pmf_summable γ).mul_right B) (fun c z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (Ic_abs hb i c z.1 z.2) ENNReal.toReal_nonneg

lemma dev_cont_b (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) (i : Fin n) (r : MixedProfile A) :
    Continuous (fun b : A i => G.devPayoff i r γ b) :=
  (dev_cont hu hb γ i).comp (Continuous.prodMk_right r)

/-- The expected deviation payoff `∫ D(α, b) dα_i(b)`. -/
def Rv (G : StageGame n A Y) (γ : PMF G.C) (i : Fin n) (r : MixedProfile A) : ℝ :=
  ∫ b, G.devPayoff i r γ b ∂(r i : Measure (A i))

lemma Rv_cont (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) (i : Fin n) :
    Continuous (Rv G γ i) := by
  have hm : Continuous (fun r : MixedProfile A => r i) := continuous_apply i
  exact cont_int (fun r : MixedProfile A => r i) hm _ (dev_cont hu hb γ i)

/-- If no pure deviation beats the expected deviation payoff, `α` is a Nash profile. -/
lemma nash_of_le (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) (r : MixedProfile A)
    (hle : ∀ i b, G.devPayoff i r γ b ≤ Rv G γ i r) : r ∈ G.nash γ := by
  intro i
  set D : A i → ℝ := fun b => G.devPayoff i r γ b
  have hDc : Continuous D := dev_cont_b hu hb γ i r
  have hne : Nonempty (A i) := ProbabilityMeasure.nonempty (r i)
  set M := sSup (D '' Set.univ)
  have hbdd : BddAbove (D '' Set.univ) := (isCompact_univ.image hDc).bddAbove
  have hDM : ∀ b, D b ≤ M := fun b => le_csSup hbdd ⟨b, trivial, rfl⟩
  have hMR : M ≤ Rv G γ i r :=
    csSup_le (Set.image_nonempty.2 Set.univ_nonempty) (by rintro _ ⟨b, -, rfl⟩; exact hle i b)
  set ψ : A i → ℝ := fun b => M - D b
  have hψc : Continuous ψ := continuous_const.sub hDc
  have hψ0 : 0 ≤ ψ := fun b => sub_nonneg.2 (hDM b)
  have hint : Integrable ψ (r i : Measure (A i)) := int_of_cont ψ hψc _
  have hIψ : ∫ b, ψ b ∂(r i : Measure (A i)) = M - Rv G γ i r := by
    simp only [ψ, Rv]
    rw [integral_sub (integrable_const _) (int_of_cont D hDc _)]
    simp [D]
  have hz : ∫ b, ψ b ∂(r i : Measure (A i)) = 0 :=
    le_antisymm (by rw [hIψ]; linarith) (integral_nonneg hψ0)
  have hae := (integral_eq_zero_iff_of_nonneg hψ0 hint).1 hz
  have hcl : IsClosed {b | ψ b = 0} := isClosed_eq hψc continuous_const
  have hsub := Measure.support_subset_of_isClosed hcl hae
  intro b hb
  have hψb : ψ b = 0 := hsub hb
  intro b'
  have := hDM b'
  simp only [ψ] at hψb
  show D b' ≤ D b
  linarith

end

end ReputationExit.NE

-- ===== part NE2 =====


namespace ReputationExit.NE

open MeasureTheory Filter Topology Finset

noncomputable section

open Classical in
/-- The degenerate lottery on `t`. -/
def delta {T : Type*} [Fintype T] (t : T) : T → ℝ := fun t' => if t' = t then 1 else 0

lemma delta_lottery {T : Type*} [Fintype T] (t : T) : AGT.IsLottery (delta t) := by
  classical
  refine ⟨fun t' => by unfold delta; split_ifs <;> norm_num, ?_⟩
  unfold delta; simp

variable {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]

lemma pp_update (σ : ∀ j, S j → ℝ) (i : Fin n) (τ : S i → ℝ) (s : ∀ j, S j) :
    AGT.profileProb (Function.update σ i τ) s = τ (s i) * ∏ j ∈ univ.erase i, σ j (s j) := by
  unfold AGT.profileProb
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma pp_eq (σ : ∀ j, S j → ℝ) (i : Fin n) (s : ∀ j, S j) :
    AGT.profileProb σ s = σ i (s i) * ∏ j ∈ univ.erase i, σ j (s j) := by
  unfold AGT.profileProb
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]

lemma rest_update (σ : ∀ j, S j → ℝ) (i : Fin n) (s : ∀ j, S j) (t : S i) :
    ∏ j ∈ univ.erase i, σ j (Function.update s i t j) = ∏ j ∈ univ.erase i, σ j (s j) :=
  Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Linearity of the expected payoff in player `i`'s lottery. -/
lemma sum_split (σ : ∀ j, S j → ℝ) (i : Fin n) (g : (∀ j, S j) → ℝ) :
    ∑ s, AGT.profileProb σ s * g s =
      ∑ t, σ i t * ∑ s, AGT.profileProb (Function.update σ i (delta t)) s * g s := by
  classical
  simp_rw [pp_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pp_eq σ i s]
  simp only [delta, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_assoc]

/-- A pure deviation to `t`, as a reindexing. -/
lemma sum_dev (σ : ∀ j, S j → ℝ) (i : Fin n) (hσ : ∑ t, σ i t = 1) (t : S i)
    (g : (∀ j, S j) → ℝ) :
    ∑ s, AGT.profileProb (Function.update σ i (delta t)) s * g s =
      ∑ s, AGT.profileProb σ s * g (Function.update s i t) := by
  classical
  set H : (∀ j, S j) → ℝ := fun s => (∏ j ∈ univ.erase i, σ j (s j)) * g s
  have hL : ∑ s, AGT.profileProb (Function.update σ i (delta t)) s * g s =
      ∑ s ∈ univ.filter (fun s => s i = t), H s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [pp_update]
    simp only [delta, H]
    split_ifs <;> ring
  have hfib : ∀ x : S i, ∑ s ∈ univ.filter (fun s => s i = x), H (Function.update s i t) =
      ∑ s ∈ univ.filter (fun s => s i = t), H s := by
    intro x
    refine Finset.sum_nbij' (fun s => Function.update s i t) (fun s => Function.update s i x)
      ?_ ?_ ?_ ?_ ?_
    · intro s _; simp
    · intro s _; simp
    · intro s hs
      have hs' : s i = x := by simpa using hs
      simp only [Function.update_idem]
      rw [← hs', Function.update_eq_self]
    · intro s hs
      have hs' : s i = t := by simpa using hs
      simp only [Function.update_idem]
      rw [← hs', Function.update_eq_self]
    · intro s _; rfl
  have hR : ∑ s, AGT.profileProb σ s * g (Function.update s i t) =
      ∑ x, σ i x * ∑ s ∈ univ.filter (fun s => s i = x), H (Function.update s i t) := by
    rw [← Finset.sum_fiberwise univ (fun s => s i)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [pp_eq σ i s, hs]
    simp only [H, rest_update]
    ring
  rw [hL, hR]
  simp_rw [hfib]
  rw [← Finset.sum_mul, hσ, one_mul]

end

end ReputationExit.NE

-- ===== part NE3 =====


namespace ReputationExit.NE

open MeasureTheory Filter Topology Finset ReputationExit.L3

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)]

/-- The discrete law with weights `w` on the finite set `F`. -/
def nu {B : Type*} [MeasurableSpace B] (F : Finset B) (w : F → ℝ) : Measure F :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac t

lemma nu_single {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] (F : Finset B)
    (w : F → ℝ) (t : F) : nu F w {t} = ENNReal.ofReal (w t) := by
  classical
  unfold nu
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single t]
  · rw [Measure.dirac_apply' _ (measurableSet_singleton t)]; simp
  · intro b _ hb
    rw [Measure.dirac_apply' _ (measurableSet_singleton t)]
    simp [hb]
  · simp

lemma nu_univ {B : Type*} [MeasurableSpace B] (F : Finset B) (w : F → ℝ)
    (hw : AGT.IsLottery w) : nu F w Set.univ = 1 := by
  unfold nu
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hw.1 t), hw.2, ENNReal.ofReal_one]

lemma nu_prob {B : Type*} [MeasurableSpace B] (F : Finset B) (w : F → ℝ)
    (hw : AGT.IsLottery w) : IsProbabilityMeasure (nu F w) := ⟨nu_univ F w hw⟩

/-- The mixed profile induced by a finite lottery profile. -/
def alphaOf (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hσ : AGT.IsMixedProfile σ) :
    MixedProfile A := fun j =>
  ⟨(nu (F j) (σ j)).map Subtype.val, by
    haveI := nu_prob (F j) (σ j) (hσ j)
    exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable⟩

lemma alphaOf_coe (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hσ : AGT.IsMixedProfile σ)
    (j : Fin n) : ((alphaOf F σ hσ j : ProbabilityMeasure (A j)) : Measure (A j)) =
      (nu (F j) (σ j)).map Subtype.val := rfl

lemma int_single (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hσ : AGT.IsMixedProfile σ)
    (i : Fin n) (h : A i → ℝ) (hh : Continuous h) :
    ∫ b, h b ∂((alphaOf F σ hσ i : ProbabilityMeasure (A i)) : Measure (A i)) =
      ∑ t, σ i t * h t := by
  haveI := nu_prob (F i) (σ i) (hσ i)
  rw [alphaOf_coe, integral_map measurable_subtype_coe.aemeasurable
    hh.measurable.aestronglyMeasurable]
  rw [integral_fintype (hf := Integrable.of_finite)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Measure.real, nu_single, ENNReal.toReal_ofReal ((hσ i).1 t), smul_eq_mul]

lemma int_prof (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hσ : AGT.IsMixedProfile σ)
    (g : (∀ j, A j) → ℝ) (hg : Continuous g) :
    ∫ a, g a ∂(profileMeasure (alphaOf F σ hσ)) =
      ∑ s, AGT.profileProb σ s * g (fun j => (s j : A j)) := by
  haveI : ∀ j, IsProbabilityMeasure (nu (F j) (σ j)) := fun j => nu_prob (F j) (σ j) (hσ j)
  haveI : ∀ j, IsProbabilityMeasure ((nu (F j) (σ j)).map (Subtype.val : F j → A j)) :=
    fun j => Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have e : profileMeasure (alphaOf F σ hσ) =
      (Measure.pi (fun j => nu (F j) (σ j))).map (fun x j => (x j : A j)) := by
    unfold profileMeasure
    simp only [alphaOf_coe]
    haveI : ∀ j, SigmaFinite ((nu (F j) (σ j)).map (Subtype.val : F j → A j)) :=
      fun j => inferInstance
    exact (Measure.pi_map_pi (X := fun j => (F j : Type _)) (Y := A)
      (μ := fun j => nu (F j) (σ j)) (f := fun j => (Subtype.val : F j → A j))
      (fun j => measurable_subtype_coe.aemeasurable)).symm
  have hφ : Measurable (fun (x : ∀ j, F j) (j : Fin n) => (x j : A j)) :=
    measurable_pi_lambda _ (fun j => measurable_subtype_coe.comp (measurable_pi_apply j))
  rw [e, integral_map hφ.aemeasurable hg.measurable.aestronglyMeasurable]
  rw [integral_fintype (hf := Integrable.of_finite)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Measure.real, Measure.pi_singleton, smul_eq_mul]
  congr 1
  unfold AGT.profileProb
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [nu_single, ENNReal.toReal_ofReal ((hσ j).1 _)]

end

end ReputationExit.NE

-- ===== part NE4 =====


namespace ReputationExit.NE

open MeasureTheory Filter Topology Finset ReputationExit.L3 ReputationExit.ValueAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)]
    {G : StageGame n A Y}

lemma coe_update (F : ∀ j, Finset (A j)) (s : ∀ j, F j) (i : Fin n) (t : F i) :
    (fun j => ((Function.update s i t j : F j) : A j)) =
      Function.update (fun j => (s j : A j)) i (t : A i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The finite game's payoff: the expected stage payoff against `γ`. -/
def Ufin (G : StageGame n A Y) (γ : PMF G.C) (F : ∀ j, Finset (A j)) :
    Fin n → (∀ j, F j) → ℝ := fun i s =>
  ∑' c : G.C, (γ c).toReal * G.u i (fun j => (s j : A j)) c

lemma dev_fin (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C)
    (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hσ : AGT.IsMixedProfile σ) (i : Fin n)
    (t : F i) :
    G.devPayoff i (alphaOf F σ hσ) γ t =
      ∑ s, AGT.profileProb σ s * Ufin G γ F i (Function.update s i t) := by
  rw [dev_eq]
  have hI : ∀ c : G.C, Ic G i c (alphaOf F σ hσ) t =
      ∑ s, AGT.profileProb σ s * G.u i (fun j => ((Function.update s i t j : F j) : A j)) c := by
    intro c
    unfold Ic
    have hg : Continuous (fun a : (∀ j, A j) => G.u i (Function.update a i (t : A i)) c) :=
      (hu i).comp (((continuous_update i).comp (continuous_id.prodMk continuous_const)).prodMk
        continuous_const :
        Continuous fun a : (∀ j, A j) => ((Function.update a i (t : A i), c) : (∀ j, A j) × G.C))
    rw [int_prof F σ hσ _ hg]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [coe_update]
  simp_rw [hI, Finset.mul_sum]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold Ufin
    rw [← (w_summable γ _ B (fun c => hb i _ c c.2)).tsum_mul_left]
    refine tsum_congr (fun c => ?_)
    ring
  · intro s _
    have := (w_summable γ (fun c => G.u i (fun j => ((Function.update s i t j : F j) : A j)) c) B
      (fun c => hb i _ c c.2)).mul_left (AGT.profileProb σ s)
    refine this.congr (fun c => ?_)
    ring

lemma nash_fin_le (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) {B : ℝ}
    (hb : ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C)
    (F : ∀ j, Finset (A j)) (σ : ∀ j, F j → ℝ) (hN : AGT.IsMixedNash (Ufin G γ F) σ)
    (i : Fin n) (t : F i) :
    G.devPayoff i (alphaOf F σ hN.1) γ t ≤ Rv G γ i (alphaOf F σ hN.1) := by
  have hdev : ∀ t' : F i, G.devPayoff i (alphaOf F σ hN.1) γ t' =
      AGT.expectedPayoff (Ufin G γ F) (Function.update σ i (delta t')) i := by
    intro t'
    rw [dev_fin hu hb γ F σ hN.1 i t']
    unfold AGT.expectedPayoff
    rw [sum_dev σ i (hN.1 i).2 t']
  have hR : Rv G γ i (alphaOf F σ hN.1) = AGT.expectedPayoff (Ufin G γ F) σ i := by
    unfold Rv
    rw [int_single F σ hN.1 i _ (dev_cont_b hu hb γ i _)]
    unfold AGT.expectedPayoff
    rw [sum_split σ i]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    rw [hdev t']
    rfl
  rw [hdev t, hR]
  exact hN.2 i (delta t) (delta_lottery t)

/-- **Existence of Nash equilibrium** of the short-run game: under the standing continuity and
boundedness assumptions, `N(γ)` is nonempty for every long-run mixed action `γ`. -/
theorem nash_nonempty [∀ i, Nonempty (A i)]
    (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2)
    (hB : ∃ B : ℝ, ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) (γ : PMF G.C) :
    (G.nash γ).Nonempty := by
  classical
  obtain ⟨B, hb⟩ := hB
  have hd : ∀ j, ∃ d : ℕ → A j, DenseRange d := fun j => TopologicalSpace.exists_dense_seq (A j)
  choose d hdense using hd
  let F : ℕ → ∀ j, Finset (A j) := fun k j => (Finset.range (k + 1)).image (d j)
  have hmem : ∀ k j m, m ≤ k → d j m ∈ F k j := fun k j m hm =>
    Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩
  haveI hne : ∀ k j, Nonempty (F k j) := fun k j => ⟨⟨d j 0, hmem k j 0 (Nat.zero_le k)⟩⟩
  have hex : ∀ k, ∃ σ : ∀ j, F k j → ℝ, AGT.IsMixedNash (Ufin G γ (F k)) σ :=
    fun k => AGT.nash_existence (fun j => (F k j : Type _)) (Ufin G γ (F k))
  choose σ hσ using hex
  let α : ℕ → MixedProfile A := fun k => alphaOf (F k) (σ k) (hσ k).1
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map α atTop)
  let K : ℕ → Set (MixedProfile A) := fun m =>
    {r | ∀ i, G.devPayoff i r γ (d i m) ≤ Rv G γ i r}
  have hKc : ∀ m, IsClosed (K m) := by
    intro m
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le
      ((dev_cont hu hb γ i).comp (continuous_id.prodMk continuous_const)) (Rv_cont hu hb γ i))
  have hKe : ∀ m, K m ∈ Filter.map α atTop := by
    intro m
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨m, fun k hk => ?_⟩
    intro i
    exact nash_fin_le hu hb γ (F k) (σ k) (hσ k) i ⟨d i m, hmem k i m hk⟩
  have hxK : ∀ m, x ∈ K m := by
    intro m
    have : x ∈ closure (K m) :=
      mem_closure_iff_clusterPt.2 (hx.mono (Filter.le_principal_iff.2 (hKe m)))
    rwa [(hKc m).closure_eq] at this
  refine ⟨x, nash_of_le hu hb γ x (fun i b => ?_)⟩
  have hcl : IsClosed {b : A i | G.devPayoff i x γ b ≤ Rv G γ i x} :=
    isClosed_le (dev_cont_b hu hb γ i x) continuous_const
  have hsub : Set.range (d i) ⊆ {b : A i | G.devPayoff i x γ b ≤ Rv G γ i x} := by
    rintro _ ⟨m, rfl⟩; exact hxK m i
  have := closure_minimal hsub hcl
  rw [(hdense i).closure_range] at this
  exact this (Set.mem_univ b)

end

end ReputationExit.NE

-- ===== part SE1 =====


namespace ReputationExit.SE

open MeasureTheory Filter Topology ReputationExit.ValueAux

noncomputable section

/-! ## Full-support lotteries and trembles -/

/-- A geometric law on `ℕ` (full support). -/
def geom : PMF ℕ :=
  PMF.normalize (fun k : ℕ => (2 : ENNReal)⁻¹ ^ k)
    (by rw [ENNReal.tsum_geometric]; simp)
    (by rw [ENNReal.tsum_geometric]; norm_num)

lemma geom_pos (k : ℕ) : 0 < geom k := by
  unfold geom
  rw [PMF.normalize_apply]
  refine ENNReal.mul_pos (by simp) (ENNReal.inv_ne_zero.2 ?_)
  rw [ENNReal.tsum_geometric]; norm_num

/-- A full-support lottery on a countable nonempty set. -/
lemma exists_full {C : Set ℝ} (hC : C.Countable) (h0 : (0 : ℝ) ∈ C) :
    ∃ ν : PMF C, ∀ c, 0 < ν c := by
  obtain ⟨f, hf⟩ := hC.exists_eq_range ⟨0, h0⟩
  let g : ℕ → C := fun k => ⟨f k, by rw [hf]; exact ⟨k, rfl⟩⟩
  refine ⟨geom.map g, fun c => ?_⟩
  rw [PMF.apply_pos_iff, PMF.support_map]
  obtain ⟨k, hk⟩ : ∃ k, f k = (c : ℝ) := by
    have hc : (c : ℝ) ∈ Set.range f := hf ▸ c.2
    exact hc
  refine ⟨k, (PMF.apply_pos_iff _ _).1 (geom_pos k), Subtype.ext hk⟩

/-- The tremble `e τ + (1-e) ν`. -/
def trem {C : Set ℝ} (e : ℝ) (τ ν : PMF C) : PMF C :=
  (coin e).bind (fun b => if b then τ else ν)

lemma trem_apply {C : Set ℝ} (e : ℝ) (τ ν : PMF C) (c : C) :
    trem e τ ν c = ENNReal.ofReal (clip01 e) * τ c + ENNReal.ofReal (1 - clip01 e) * ν c := by
  unfold trem
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin]

lemma clip_of' {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

/-- The tremble weight sequence `e_n = 1 - 1/(n+2)`. -/
def ew (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

lemma ew_mem (k : ℕ) : ew k ∈ Set.Ico (0 : ℝ) 1 := by
  unfold ew
  have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  constructor
  · rw [sub_nonneg, div_le_one this]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith

lemma ew_tendsto : Tendsto ew atTop (𝓝 1) := by
  unfold ew
  have h3 : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    refine h3.congr (fun k => ?_)
    push_cast; ring_nf
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

lemma trem_pos {C : Set ℝ} (τ ν : PMF C) (hν : ∀ c, 0 < ν c) (k : ℕ) (c : C) :
    0 < trem (ew k) τ ν c := by
  rw [trem_apply]
  have h1 : 0 < 1 - clip01 (ew k) := by
    rw [clip_of' (ew_mem k).1 (ew_mem k).2.le]; linarith [(ew_mem k).2]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by simpa using h1) (hν c).ne') le_add_self

lemma trem_tendsto {C : Set ℝ} (τ ν : PMF C) (c : C) :
    Tendsto (fun k => (trem (ew k) τ ν c).toReal) atTop (𝓝 (τ c).toReal) := by
  have e : ∀ k, (trem (ew k) τ ν c).toReal =
      ew k * (τ c).toReal + (1 - ew k) * (ν c).toReal := by
    intro k
    rw [trem_apply, clip_of' (ew_mem k).1 (ew_mem k).2.le, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ew_mem k).1,
      ENNReal.toReal_ofReal (by linarith [(ew_mem k).2])]
  simp_rw [e]
  have := ((ew_tendsto.mul (tendsto_const_nhds (x := (τ c).toReal))).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub ew_tendsto).mul
      (tendsto_const_nhds (x := (ν c).toReal))))
  simpa using this

/-! ## Verification of sequential rationality -/

variable {R Y : Type*} [Fintype Y] {E : Env R Y}

/-- A bounded function `W` that satisfies the Bellman equation of `σ` and dominates all one-shot
deviations is the value of `σ`, and `σ.long` is sequentially rational. -/
lemma verify_seq {q B : ℝ} (hb : Bounds E 1 q B) (hq : 1 * q < 1) (σ : E.Strategy)
    (W : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h, |W h| ≤ K)
    (heq : ∀ h, W h = ∑' c, (σ.long h c).toReal * (E.pay (σ.short h) c +
      1 * ∑ y, E.survSig (σ.short h) c y * W (h ++ [(y, c)])))
    (hone : ∀ h c, E.pay (σ.short h) c +
      1 * ∑ y, E.survSig (σ.short h) c y * W (h ++ [(y, c)]) ≤ W h) :
    (∀ h, E.contValue 1 σ.long σ.short h = W h) ∧
      ∀ h (τ : E.History → PMF E.C),
        E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h := by
  have hval : ∀ h, E.contValue 1 σ.long σ.short h = W h := fun h =>
    le_antisymm (cont_le_V E hb hq σ.long σ.short W K hK hW (fun h => (heq h).symm.le) h)
      (V_le_cont E hb hq σ.long σ.short W K hK hW (fun h => (heq h).le) h)
  refine ⟨hval, fun h τ => ?_⟩
  rw [hval h]
  refine cont_le_V E hb hq τ σ.short W K hK hW (fun h' => ?_) h
  exact w_le_const (τ h') _ _ (W h') (fun c => bell_abs E hb (σ.short h') W h' K hK hW c)
    (fun c => hone h' c)

/-! ## Likelihoods -/

lemma lik_zero (τ : E.History → PMF E.C) (h : E.History) (s : Fin h.length)
    (hs : τ (h.take s) (h.get s).2 = 0) : E.actionLik τ h = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hs, ENNReal.toReal_zero])

lemma hist_zero (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) (s : Fin h.length)
    (hs : τ (h.take s) (h.get s).2 = 0) : E.histProb τ σS h = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ s) (by
    unfold Env.stepProb; rw [hs, ENNReal.toReal_zero, zero_mul])

lemma lik_pos (τ : E.History → PMF E.C) (h : E.History) (hpos : ∀ g c, 0 < τ g c) :
    0 < E.actionLik τ h :=
  Finset.prod_pos (fun s _ => ENNReal.toReal_pos (hpos _ _).ne' (PMF.apply_ne_top _ _))

lemma lik_tendsto' (τn : ℕ → E.History → PMF E.C) (τ : E.History → PMF E.C)
    (hτ : ∀ h c, Tendsto (fun n => (τn n h c).toReal) atTop (𝓝 (τ h c).toReal))
    (g : E.History) :
    Tendsto (fun n => E.actionLik (τn n) g) atTop (𝓝 (E.actionLik τ g)) := by
  unfold Env.actionLik
  exact tendsto_finsetProd _ (fun s _ => hτ _ _)

lemma lik_committed_one (cstar : E.C) (h : E.History) (hc : ∀ x ∈ h, x.2 = cstar) :
    E.actionLik (Env.committed cstar) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := hc _ (List.get_mem h s)
  rw [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_committed_zero (cstar : E.C) (h : E.History) (x : Y × E.C) (hx : x ∈ h)
    (hne : x.2 ≠ cstar) : E.actionLik (Env.committed cstar) h = 0 := by
  obtain ⟨s, hs⟩ := List.get_of_mem hx
  rw [List.get_eq_getElem] at hs
  refine lik_zero _ h s ?_
  simp [Env.committed, hs, hne]

lemma hist_committed_zero (cstar : E.C) (σS : E.History → R) (h : E.History) (x : Y × E.C)
    (hx : x ∈ h) (hne : x.2 ≠ cstar) : E.histProb (Env.committed cstar) σS h = 0 := by
  obtain ⟨s, hs⟩ := List.get_of_mem hx
  rw [List.get_eq_getElem] at hs
  refine hist_zero _ σS h s ?_
  simp [Env.committed, hs, hne]

/-- Posterior one after a non-`c*` action, for fully supported trembles. -/
lemma post_one (p : ℝ) (hp : 0 < p) (τ : E.History → PMF E.C) (hpos : ∀ g c, 0 < τ g c)
    (cstar : E.C) (h : E.History) (x : Y × E.C) (hx : x ∈ h) (hne : x.2 ≠ cstar) :
    E.actionPosterior p τ cstar h = 1 := by
  unfold Env.actionPosterior
  rw [lik_committed_zero cstar h x hx hne, mul_zero, add_zero]
  exact div_self (mul_pos hp (lik_pos τ h hpos)).ne'

/-- Bayes' rule gives one after a non-`c*` action. -/
lemma bayes_one (p : ℝ) (σ : E.Strategy) (cstar : E.C) (h : E.History) (x : Y × E.C)
    (hx : x ∈ h) (hne : x.2 ≠ cstar) (hu : 0 < E.uncondProb p σ cstar h) :
    E.bayes p σ cstar h = 1 := by
  unfold Env.bayes
  unfold Env.uncondProb at hu ⊢
  rw [hist_committed_zero cstar σ.short h x hx hne, mul_zero, add_zero] at hu ⊢
  exact div_self hu.ne'

end

end ReputationExit.SE

-- ===== part P3A =====


namespace ReputationExit.P3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SE

noncomputable section

lemma mixBelief_pure_self {C : Set ℝ} (μ : ℝ) (c : C) : mixBelief μ (PMF.pure c) c = PMF.pure c := by
  ext x
  have h0 : 0 ≤ clip01 μ := le_max_left _ _
  have h1 : clip01 μ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [mixBelief_apply', ← add_mul, ← ENNReal.ofReal_add h0 (by linarith)]
  simp

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

lemma pay_add (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) (m : ℝ) :
    G.toEnv.pay α c + G.toEnv.surv α c * m =
      StageGame.expect α (fun a => G.f a c * (G.v a c + m)) := by
  show StageGame.expect α (fun a => G.f a c * G.v a c) +
    StageGame.expect α (fun a => G.f a c) * m = _
  unfold StageGame.expect
  have e : (fun a => G.f a c * (G.v a c + m)) = fun a => G.f a c * G.v a c + G.f a c * m := by
    funext a; ring
  rw [e, integral_add (f := fun a => G.f a c * G.v a c) (g := fun a => G.f a c * m)
    (int_cont _ _ ((f_cont h c).mul (v_cont h c)))
    ((int_cont _ _ (f_cont h c)).mul_const m), integral_mul_const]

/-- Assumption 1, integrated: `0` maximizes `f(α,c)[v(α,c)+m]` for `m ≥ 0`. -/
lemma A1_int (h : SA G ξ Bv) (hA1 : G.Assumption1) (α : MixedProfile A) (c : G.toEnv.C)
    (m : ℝ) (hm : 0 ≤ m) :
    G.toEnv.pay α c + G.toEnv.surv α c * m ≤
      G.toEnv.pay α G.toEnv.zero + G.toEnv.surv α G.toEnv.zero * m := by
  by_cases hc : c = G.toEnv.zero
  · rw [hc]
  · rw [pay_add h, pay_add h]
    have hc' : (c : ℝ) ≠ 0 := fun e => hc (Subtype.ext e)
    exact (int_lt α _ _ ((f_cont h c).mul ((v_cont h c).add continuous_const))
      ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
      (fun a => A1_strict hA1 a m hm c hc')).le

lemma rv_fix (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.pay α c + G.toEnv.surv α c * G.toEnv.repeatedValue 1 α c =
      G.toEnv.repeatedValue 1 α c := by
  unfold Env.repeatedValue
  have := surv_lt_one h α c
  have hne : (1 : ℝ) - 1 * G.toEnv.surv α c ≠ 0 := by linarith
  rw [eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
  ring

lemma sum_const_W (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) (w : ℝ) :
    ∑ y, G.toEnv.survSig α c y * w = G.toEnv.surv α c * w := by
  rw [← Finset.sum_mul, ← surv_eq_sum h]

lemma upperStatic_ge (h : SA G ξ Bv) (α : MixedProfile A)
    (hα : α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) :
    G.toEnv.repeatedValue 1 α G.toEnv.zero ≤ G.toEnv.upperStatic 1 :=
  le_csSup (rv_bdd_above h _ _) ⟨α, hα, rfl⟩

lemma Vstar_nonneg (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) : 0 ≤ G.toEnv.lowerStackelberg 1 := by
  rw [Vstar_eq h hcs]
  unfold Env.lowerResp
  rcases Set.eq_empty_or_nonempty (G.toEnv.resp (PMF.pure cstar)) with he | hne
  · rw [he, Set.image_empty, Real.sInf_empty]
  · exact le_csInf (hne.image _) (by rintro _ ⟨r, -, rfl⟩; exact rv_nonneg h r cstar)

/-- Strict IC forces `c* ≠ 0` once `N(0) ≠ ∅`. -/
lemma cstar_ne_zero' (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) :
    cstar ≠ G.toEnv.zero := by
  intro hz
  have hb : G.toEnv.binary 0 cstar = PMF.pure G.toEnv.zero := by
    unfold Env.binary; rw [hz, binary_zero_zero]
  have := hIC 0 ⟨le_refl 0, zero_le_one⟩ α0 (by rw [hb]; exact hα0)
  rw [hz] at this
  have hs := surv_pos h α0 G.toEnv.zero
  have h1 : G.toEnv.upperStatic 1 < G.toEnv.lowerStackelberg 1 := by nlinarith
  have h2 : G.toEnv.lowerStackelberg 1 ≤ G.toEnv.repeatedValue 1 α0 G.toEnv.zero := by
    rw [Vstar_eq h hcs, hz]
    exact csInf_le (rv_bdd_below h _ _) ⟨α0, hα0, rfl⟩
  have h3 := upperStatic_ge h α0 hα0
  linarith

/-- The key deviation bound used in both constructions: at `α* ∈ N(c*)`, deviating from `c*`
into a punishment phase worth `rv(α₀,0)` is strictly worse than `V_*`-continuation at `c*`. -/
lemma dev_lt (h : SA G ξ Bv) (hA1 : G.Assumption1) {cstar : G.toEnv.C}
    (hz : cstar ≠ G.toEnv.zero) (hIC : G.toEnv.StrictIC 1 cstar)
    (αs : MixedProfile A) (hαs : αs ∈ G.toEnv.resp (PMF.pure cstar))
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) (c : G.toEnv.C)
    (V : ℝ) (hV : G.toEnv.lowerStackelberg 1 ≤ V) :
    G.toEnv.pay αs c + G.toEnv.surv αs c * G.toEnv.repeatedValue 1 α0 G.toEnv.zero <
      G.toEnv.pay αs cstar + G.toEnv.surv αs cstar * V := by
  have hm := rv_nonneg h α0 G.toEnv.zero
  have h1 := A1_int h hA1 αs c _ hm
  have h2 := upperStatic_ge h α0 hα0
  have hs0 := surv_pos h αs G.toEnv.zero
  have hss := surv_pos h αs cstar
  have hb : G.toEnv.binary 1 cstar = PMF.pure cstar := by
    unfold Env.binary; exact mixTwo_one _ _ hz
  have h3 := hIC 1 ⟨zero_le_one, le_refl 1⟩ αs (by rw [hb]; exact hαs)
  nlinarith

end

end ReputationExit.P3

-- ===== part P3D =====


namespace ReputationExit.P3D

open MeasureTheory Filter Topology Set ReputationExit.ValueAux ReputationExit.TopAux
  ReputationExit.L3

noncomputable section

lemma mixTwo_zero {C : Set ℝ} (c d : C) : mixTwo 0 c d = PMF.pure d := by
  ext x
  rw [mixTwo_apply, PMF.pure_apply]
  have : clip01 0 = 0 := by simp [clip01]
  rw [this]
  by_cases hx : x = d
  · subst hx; simp
  · simp [hx]

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]

/-- Expectations only see the support. -/
lemma expect_congr_supp (α : MixedProfile A) (h k : (∀ i, A i) → ℝ) (S : Set (∀ i, A i))
    (hS : (profileMeasure α).support ⊆ S) (hhk : ∀ a ∈ S, h a = k a) :
    StageGame.expect α h = StageGame.expect α k := by
  unfold StageGame.expect
  refine integral_congr_ae ?_
  exact Filter.mem_of_superset Measure.support_mem_ae (fun a ha => hhk a (hS ha))

/-- **Design lemma of Proposition 3 for a finite action set.** -/
theorem design_finite (G : StageGame n A Y) (hUV : G.StandingUV)
    (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hfin : G.C.Finite) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ε' > ε, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ α ∈ G'.toEnv.resp (G'.toEnv.binary β cstar),
          G'.toEnv.pay α G'.toEnv.zero +
            G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' := by
  intro M ε hM hε
  -- nonemptiness
  have hNe : (G.toEnv.resp (PMF.pure chat)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.image_empty, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨αh, hαh⟩ := hNe
  haveI : ∀ i, Nonempty (A i) := fun i => (αh i).nonempty
  obtain ⟨hC, hu, hBu, hv, ⟨Bv, hvb⟩, hv0, hρ0, hρm⟩ := hUV
  have a0 : ∀ i, A i := fun i => Classical.arbitrary _
  have hBv : 0 ≤ Bv := (abs_nonneg _).trans (hvb a0 0 G.zero_mem)
  have hvle : ∀ a, ∀ c ∈ G.C, G.v a c ≤ Bv := fun a c hc => (le_abs_self _).trans (hvb a c hc)
  set vh := sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)) with hvh
  -- separator
  set K0 := closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support)
  set K1 := closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support)
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure : IsClosed K0)
    (isClosed_closure : IsClosed K1) (Set.disjoint_iff_inter_eq_empty.2 hsep)
  have hsupp0 : ∀ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support ⊆ K0 :=
    fun α hα => (Set.subset_biUnion_of_mem (u := fun α => (profileMeasure α).support) hα).trans
      subset_closure
  have hsupp1 : ∀ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support ⊆ K1 :=
    fun α hα => (Set.subset_biUnion_of_mem (u := fun α => (profileMeasure α).support) hα).trans
      subset_closure
  -- constants
  set K : ℝ := M + Bv + 2 with hK
  have hKpos : 0 < K := by linarith
  set ξ : ℝ := vh / (vh + K) with hξdef
  have hξ : 0 < ξ := div_pos hpos (by linarith)
  have hξ1 : ξ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1ξ : 1 - ξ = K / (vh + K) := by
    rw [hξdef]; field_simp; ring
  set W : ℝ := Bv + Bv / ξ + 1 with hW
  have hWpos : 0 < W := by have := div_nonneg hBv hξ.le; linarith
  set ρ : ℝ := min (ε / (2 * W)) (min (1 / (2 * (Bv + 1))) ((1 - ξ) / 2)) with hρdef
  have hρpos : 0 < ρ := lt_min (div_pos hε (by linarith))
    (lt_min (div_pos one_pos (by linarith)) (by linarith))
  have hρW : ρ ≤ ε / (2 * W) := min_le_left _ _
  have hρB : ρ ≤ 1 / (2 * (Bv + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρξ : ρ ≤ (1 - ξ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set f' : (∀ i, A i) → ℝ → ℝ := fun a _ => ρ + (1 - ξ - ρ) * g a with hf'
  set G' : StageGame n A Y := { G with f := f' } with hG'
  have hgc : Continuous (fun a : (∀ i, A i) => g a) := g.continuous
  have hf'c : Continuous fun x : (∀ j, A j) × G'.C => G'.f x.1 x.2 :=
    continuous_const.add (continuous_const.mul (hgc.comp continuous_fst))
  have hf'pos : ∀ a, 0 < f' a 0 := fun a => by
    have := (hg01 a).1; simp only [hf']; nlinarith
  have hf'le : ∀ a, f' a 0 ≤ 1 - ξ := fun a => by
    have := (hg01 a).2; simp only [hf']; nlinarith
  have hSF : G'.StandingF ξ := ⟨hξ, hf'c, fun a c _ => ⟨hf'pos a, hf'le a⟩⟩
  have hS : SA G' ξ Bv := ⟨hξ, hξ1, hBv, hu, hv, hvb, hv0, hρ0, hρm, hρ, hf'c,
    fun a c _ => hf'pos a, fun a c _ => hf'le a⟩
  -- survival is independent of the action
  have hsurv : ∀ α (c d : G'.toEnv.C), G'.toEnv.surv α c = G'.toEnv.surv α d := fun _ _ _ => rfl
  have hpay_le : ∀ α (c : G'.toEnv.C), G'.toEnv.pay α c ≤ Bv * G'.toEnv.surv α c := by
    intro α c
    show StageGame.expect α (fun a => G'.f a c * G'.v a c) ≤ Bv * StageGame.expect α (fun a => G'.f a c)
    unfold StageGame.expect
    rw [← integral_const_mul]
    refine integral_mono (int_cont α _ ((f_cont hS c).mul (v_cont hS c)))
      (int_cont α _ (continuous_const.mul (f_cont hS c))) (fun a => ?_)
    have := hvle a c c.2
    have := hf'pos a
    simp only
    show f' a c * G.v a c ≤ Bv * f' a c
    nlinarith
  -- values at chat
  have hNh : ∀ α ∈ G'.toEnv.resp (PMF.pure chat), K ≤ G'.toEnv.repeatedValue 1 α chat := by
    intro α hα
    have hα' : α ∈ G.toEnv.resp (PMF.pure chat) := hα
    have hs : G'.toEnv.surv α chat = 1 - ξ := by
      show StageGame.expect α (fun a => f' a chat) = 1 - ξ
      rw [expect_congr_supp α _ (fun _ => 1 - ξ) K1 (hsupp1 α hα') (fun a ha => by
        simp only [hf']; rw [hg1 ha]; simp)]
      simp [StageGame.expect]
    have hp : G'.toEnv.pay α chat = (1 - ξ) * StageGame.expect α (fun a => G.v a chat) := by
      show StageGame.expect α (fun a => f' a chat * G.v a chat) = _
      rw [expect_congr_supp α _ (fun a => (1 - ξ) * G.v a chat) K1 (hsupp1 α hα') (fun a ha => by
        simp only [hf']; rw [hg1 ha]; simp)]
      unfold StageGame.expect; rw [integral_const_mul]
    have hE : vh ≤ StageGame.expect α (fun a => G.v a chat) := by
      refine csInf_le ⟨0, ?_⟩ ⟨α, hα', rfl⟩
      rintro _ ⟨β, -, rfl⟩
      exact integral_nonneg (fun a => hv0 a chat chat.2)
    unfold Env.repeatedValue
    rw [hs, hp, one_mul, show 1 - (1 - ξ) = ξ by ring, le_div_iff₀ hξ, h1ξ, hξdef]
    rw [mul_div_assoc', div_mul_eq_mul_div]
    gcongr
  have hLh : K ≤ G'.toEnv.lowerResp 1 chat :=
    le_csInf (⟨_, αh, hαh, rfl⟩) (by rintro _ ⟨α, hα, rfl⟩; exact hNh α hα)
  -- values at zero
  have hN0 : ∀ α ∈ G'.toEnv.resp (PMF.pure G'.toEnv.zero), G'.toEnv.surv α G'.toEnv.zero = ρ := by
    intro α hα
    show StageGame.expect α (fun a => f' a 0) = ρ
    rw [expect_congr_supp α _ (fun _ => ρ) K0 (hsupp0 α hα) (fun a ha => by
      simp only [hf']; rw [hg0 ha]; simp)]
    simp [StageGame.expect]
  have hρ1 : ρ ≤ 1 / 2 := by
    refine hρB.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrv0 : ∀ α ∈ G'.toEnv.resp (PMF.pure G'.toEnv.zero),
      G'.toEnv.repeatedValue 1 α G'.toEnv.zero ≤ 1 := by
    intro α hα
    unfold Env.repeatedValue
    rw [hN0 α hα, one_mul, div_le_one (by linarith)]
    have := hpay_le α G'.toEnv.zero
    rw [hN0 α hα] at this
    have h2 : ρ * (2 * (Bv + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by linarith)] at hρB; linarith
    nlinarith
  have hU0 : G'.toEnv.upperStatic 1 ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨α, hα, rfl⟩; exact hrv0 α hα) zero_le_one
  obtain ⟨α0, hα0⟩ := NE.nash_nonempty (G := G') hu hBu (PMF.pure G'.toEnv.zero)
  have hL0 : G'.toEnv.lowerResp 1 G'.toEnv.zero ≤ 1 :=
    (csInf_le (rv_bdd_below hS _ _) ⟨α0, hα0, rfl⟩).trans (hrv0 α0 hα0)
  -- the Stackelberg action
  haveI : Finite G'.toEnv.C := hfin.to_subtype
  haveI : Nonempty G'.toEnv.C := ⟨G'.toEnv.zero⟩
  obtain ⟨cstar, hmax⟩ := Finite.exists_max (G'.toEnv.lowerResp 1)
  have hcs : G'.toEnv.IsLowerStackelbergAction 1 cstar := hmax
  have hV : G'.toEnv.lowerStackelberg 1 = G'.toEnv.lowerResp 1 cstar := Vstar_eq hS hcs
  have hVK : K ≤ G'.toEnv.lowerStackelberg 1 := by rw [hV]; exact hLh.trans (hmax chat)
  have hz : cstar ≠ G'.toEnv.zero := by
    intro h; rw [h] at hV; linarith
  obtain ⟨αs, hαs⟩ := NE.nash_nonempty (G := G') hu hBu (PMF.pure cstar)
  have hVle : G'.toEnv.lowerStackelberg 1 ≤ Bv / ξ := by
    rw [hV]; exact (csInf_le (rv_bdd_below hS _ _) ⟨αs, hαs, rfl⟩).trans (rv_le hS αs cstar)
  refine ⟨ξ, hξ, f', cstar, hSF, ?_, hcs, ?_, by linarith, ?_⟩
  · -- Assumption 1
    intro a m hm
    have h2 : {c ∈ G'.C | ∀ d ∈ G'.C, G'.f a d * (G'.v a d + m) ≤ G'.f a c * (G'.v a c + m)} =
        {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right (fun _ => forall₂_congr (fun d _ => ?_))
      show f' a d * (G.v a d + m) ≤ f' a c * (G.v a c + m) ↔ _
      have : f' a d = f' a c := rfl
      rw [this, mul_le_mul_iff_of_pos_left (hf'pos a)]
      constructor <;> intro h <;> linarith
    exact ⟨h2.trans (hdom a), hdom a⟩
  · -- strict incentive compatibility
    intro β _ r _
    have hs := surv_pos hS r cstar
    have h1 := hpay_le r G'.toEnv.zero
    have h2 := pay_nonneg hS r cstar
    rw [hsurv r G'.toEnv.zero cstar] at h1 ⊢
    have : G'.toEnv.surv r cstar * G'.toEnv.upperStatic 1 ≤ G'.toEnv.surv r cstar * 1 :=
      mul_le_mul_of_nonneg_left hU0 hs.le
    have : G'.toEnv.surv r cstar * (Bv + 1) < G'.toEnv.surv r cstar * G'.toEnv.lowerStackelberg 1 :=
      mul_lt_mul_of_pos_left (by linarith) hs
    nlinarith
  · -- low payoff near β = 0
    intro ε' hε'
    set η : ℝ := ε / (2 * W) with hη
    have hηpos : 0 < η := div_pos hε (by linarith)
    have key : ∀ α : MixedProfile A, G'.toEnv.surv α G'.toEnv.zero < ρ + η →
        G'.toEnv.pay α G'.toEnv.zero +
          G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' := by
      intro α hα
      have h1 := hpay_le α G'.toEnv.zero
      have hs := surv_pos hS α G'.toEnv.zero
      have hX : 0 ≤ Bv + G'.toEnv.lowerStackelberg 1 := by linarith
      have hX' : Bv + G'.toEnv.lowerStackelberg 1 ≤ W - 1 := by linarith
      have e1 : G'.toEnv.surv α G'.toEnv.zero * (Bv + G'.toEnv.lowerStackelberg 1) ≤
          (ρ + η) * (W - 1) := by
        apply mul_le_mul hα.le hX' hX (by linarith)
      have e2 : (ρ + η) * (W - 1) < ε := by
        have : ρ + η ≤ ε / W := by
          have : ε / (2 * W) + ε / (2 * W) = ε / W := by field_simp; ring
          linarith
        calc (ρ + η) * (W - 1) ≤ ε / W * (W - 1) := mul_le_mul_of_nonneg_right this (by
              have := div_nonneg hBv hξ.le; linarith)
          _ < ε / W * W := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hWpos)
          _ = ε := div_mul_cancel₀ ε hWpos.ne'
      nlinarith
    set S' := Sset G' cstar ∩ {z : ℝ × MixedProfile A | ρ + η ≤ G'.toEnv.surv z.2 G'.toEnv.zero}
    have hcl : IsClosed {z : ℝ × MixedProfile A | ρ + η ≤ G'.toEnv.surv z.2 G'.toEnv.zero} :=
      isClosed_le continuous_const ((surv_cont hS _).comp continuous_snd)
    have hcpt : IsCompact S' := (Sset_compact hS hz).inter_right hcl
    rcases S'.eq_empty_or_nonempty with he | hne
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with β hβ α hα
      apply key
      by_contra hc; push Not at hc
      have : (β, α) ∈ S' := ⟨⟨⟨hβ.1.le, hβ.2.le⟩, hα⟩, hc⟩
      rw [he] at this; exact absurd this (Set.notMem_empty _)
    · obtain ⟨z1, hz1, hmin⟩ := hcpt.exists_isMinOn hne continuous_fst.continuousOn
      have hpos1 : 0 < z1.1 := by
        rcases lt_or_eq_of_le hz1.1.1.1 with hl | he
        · exact hl
        · exfalso
          have hr := hz1.1.2
          rw [← he] at hr
          unfold Env.binary at hr
          rw [mixTwo_zero] at hr
          have := hN0 z1.2 hr
          have := hz1.2
          simp only [Set.mem_ofPred_eq] at this
          linarith
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min z1.1 1 from lt_min hpos1 one_pos)]
        with β hβ α hα
      apply key
      by_contra hc; push Not at hc
      have hmem : (β, α) ∈ S' :=
        ⟨⟨⟨hβ.1.le, hβ.2.le.trans (min_le_right _ _)⟩, hα⟩, hc⟩
      have := hmin hmem
      simp only [Set.mem_ofPred_eq] at this
      linarith [hβ.2, min_le_left z1.1 1]

end

end ReputationExit.P3D

-- ===== part P3E =====


namespace ReputationExit.P3E

open MeasureTheory Filter Topology Set ReputationExit.ValueAux ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.P3D

noncomputable section

/-- A countable set of reals misses some `±r` with `r ∈ (0, m)`. -/
lemma exists_avoid (S : Set ℝ) (hS : S.Countable) {m : ℝ} (hm : 0 < m) :
    ∃ r ∈ Ioo 0 m, r ∉ S ∧ -r ∉ S := by
  have key : (S ∪ Neg.neg ⁻¹' S).Countable := hS.union (hS.preimage neg_injective)
  have aux := measure_sdiff_null (s := Ioo 0 m) (key.measure_zero volume)
  have len_pos : 0 < ENNReal.ofReal (m - 0) := by simp [hm]
  rw [← Real.volume_Ioo, ← aux] at len_pos
  obtain ⟨r, hr1, hr2⟩ := nonempty_of_measure_ne_zero len_pos.ne'
  exact ⟨r, hr1, fun h => hr2 (Or.inl h), fun h => hr2 (Or.inr h)⟩

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

lemma Ipay_cont2 (h : SA G ξ Bv) (i : Fin n) :
    Continuous (fun x : G.C × (MixedProfile A × A i) => Ipay G i x.1 x.2.1 x.2.2) := by
  have h1 : Continuous (fun x : (G.C × (MixedProfile A × A i)) × (∀ j, A j) =>
      ((Function.update x.2 i x.1.2.2, x.1.1) : (∀ j, A j) × G.C)) :=
    ((continuous_update i).comp (continuous_snd.prodMk
      ((continuous_snd.comp continuous_snd).comp continuous_fst))).prodMk
      (continuous_fst.comp continuous_fst)
  have hF : Continuous (Function.uncurry (fun (z : G.C × (MixedProfile A × A i))
      (a : ∀ j, A j) => G.u i (Function.update a i z.2.2) z.1)) := (h.hu i).comp h1
  have := cont_int (fun z : G.C × (MixedProfile A × A i) => pm z.2.1)
    (pm_cont.comp (continuous_fst.comp continuous_snd)) _ hF
  simpa [Ipay, pm_coe] using this

omit [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)]
  [∀ i, BorelSpace (A i)] [Fintype Y] in
lemma dev_pure (i : Fin n) (r : MixedProfile A) (c : G.C) (b : A i) :
    G.devPayoff i r (PMF.pure c) b = Ipay G i c r b := by
  unfold StageGame.devPayoff
  rw [tsum_eq_single c (fun d hd => by simp [PMF.pure_apply, hd])]
  simp [Ipay]

/-- Deviation payoff against a pure long-run action. -/
def Dp (G : StageGame n A Y) (i : Fin n) (z : G.C × MixedProfile A) (b : A i) : ℝ :=
  Ipay G i z.1 z.2 b

lemma Dp_cont (h : SA G ξ Bv) (i : Fin n) : Continuous (Function.uncurry (Dp G i)) := by
  have e : Function.uncurry (Dp G i) =
      (fun x : G.C × (MixedProfile A × A i) => Ipay G i x.1 x.2.1 x.2.2) ∘
        (fun x : (G.C × MixedProfile A) × A i => (x.1.1, (x.1.2, x.2))) := rfl
  rw [e]
  exact (Ipay_cont2 h i).comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

lemma Dp_cont_z (h : SA G ξ Bv) (i : Fin n) (z : G.C × MixedProfile A) : Continuous (Dp G i z) :=
  ((Dp_cont h i).comp (Continuous.prodMk_right z)).congr
    (fun b => Function.uncurry_apply_pair (Dp G i) z b)

def Mp (G : StageGame n A Y) (i : Fin n) (z : G.C × MixedProfile A) : ℝ :=
  sSup ((Dp G i z) '' Set.univ)

lemma Mp_cont (h : SA G ξ Bv) (i : Fin n) : Continuous (Mp G i) :=
  isCompact_univ.continuous_sSup (Dp_cont h i)

lemma Dp_le_Mp (h : SA G ξ Bv) (i : Fin n) (z : G.C × MixedProfile A) (b : A i) :
    Dp G i z b ≤ Mp G i z :=
  le_csSup ((isCompact_univ.image (Dp_cont_z h i z)).bddAbove) ⟨b, trivial, rfl⟩

def Phip (G : StageGame n A Y) (i : Fin n) (z : G.C × MixedProfile A) : ℝ :=
  ∫ b, (Mp G i z - Dp G i z b) ∂(z.2 i : Measure (A i))

lemma Phip_cont (h : SA G ξ Bv) (i : Fin n) : Continuous (Phip G i) := by
  have hm : Continuous (fun z : G.C × MixedProfile A => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hF : Continuous (Function.uncurry
      (fun (z : G.C × MixedProfile A) (b : A i) => Mp G i z - Dp G i z b)) :=
    ((Mp_cont h i).comp continuous_fst).sub (Dp_cont h i)
  exact cont_int (fun z : G.C × MixedProfile A => z.2 i) hm _ hF

lemma nash_pure_iff (h : SA G ξ Bv) [∀ i, Nonempty (A i)] (z : G.C × MixedProfile A) :
    z.2 ∈ G.toEnv.resp (PMF.pure z.1) ↔ ∀ i, Phip G i z = 0 := by
  rw [show G.toEnv.resp = G.nash from rfl]
  refine forall_congr' (fun i => ?_)
  set ψ : A i → ℝ := fun b => Mp G i z - Dp G i z b with hψ
  have hDc : Continuous (Dp G i z) := Dp_cont_z h i z
  have hψc : Continuous ψ := continuous_const.sub hDc
  have hψ0 : 0 ≤ ψ := fun b => sub_nonneg.2 (Dp_le_Mp h i z b)
  have hBR : G.bestReplies i z.2 (PMF.pure z.1) = {b | ψ b = 0} := by
    ext b
    show (∀ b', G.devPayoff i z.2 (PMF.pure z.1) b' ≤ G.devPayoff i z.2 (PMF.pure z.1) b) ↔ ψ b = 0
    simp only [dev_pure]
    show (∀ b', Dp G i z b' ≤ Dp G i z b) ↔ ψ b = 0
    constructor
    · intro hb
      have : Mp G i z ≤ Dp G i z b :=
        csSup_le (Set.image_nonempty.2 Set.univ_nonempty) (by rintro _ ⟨b', -, rfl⟩; exact hb b')
      have := Dp_le_Mp h i z b
      simp only [hψ]; linarith
    · intro hb b'
      have := Dp_le_Mp h i z b'
      simp only [hψ] at hb; linarith
  have hclosed : IsClosed {b | ψ b = 0} := isClosed_eq hψc continuous_const
  erw [hBR]
  constructor
  · intro hs
    have hae : {b | ψ b = 0} ∈ ae (z.2 i : Measure (A i)) :=
      Filter.mem_of_superset Measure.support_mem_ae hs
    exact integral_eq_zero_of_ae (Filter.mem_of_superset hae (fun b hb => hb))
  · intro hP
    have hint : Integrable ψ (z.2 i : Measure (A i)) := int_of_cont ψ hψc _
    have := (integral_eq_zero_iff_of_nonneg hψ0 hint).1 hP
    exact Measure.support_subset_of_isClosed hclosed this

/-- Upper hemicontinuity of `c ↦ N(c)` at `c = 0`. -/
lemma uhc_zero (h : SA G ξ Bv) [∀ i, Nonempty (A i)] (φ : MixedProfile A → ℝ)
    (hφ : Continuous φ) (t : ℝ)
    (h0 : ∀ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), φ α < t) :
    ∀ᶠ c in 𝓝 (G.toEnv.zero : G.C), ∀ α ∈ G.toEnv.resp (PMF.pure c), φ α < t := by
  set S := {α : MixedProfile A | t ≤ φ α}
  have hS : IsCompact S := (isClosed_le continuous_const hφ).isCompact
  set Γ := ⋂ i, {z : G.C × MixedProfile A | Phip G i z = 0}
  have hΓ : IsClosed Γ := isClosed_iInter (fun i => isClosed_eq (Phip_cont h i) continuous_const)
  have hmem : ∀ z, z ∈ Γ ↔ ∀ i, Phip G i z = 0 := fun z => by simp [Γ]
  have key := hS.eventually_forall_of_forall_eventually (x₀ := (G.toEnv.zero : G.C))
    (P := fun c α => (c, α) ∉ Γ) (fun α hα => by
      have hnot : ((G.toEnv.zero : G.C), α) ∉ Γ := fun hm => by
        have := h0 α ((nash_pure_iff h ((G.toEnv.zero : G.C), α)).2 ((hmem _).1 hm))
        exact absurd hα (not_le.2 this)
      exact hΓ.isOpen_compl.mem_nhds hnot)
  filter_upwards [key] with c hc α hα
  by_contra hlt; push Not at hlt
  exact hc α hlt ((hmem _).2 ((nash_pure_iff h (c, α)).1 hα))

end

end ReputationExit.P3E

-- ===== part P3F =====


namespace ReputationExit.P3E

open MeasureTheory Filter Topology Set ReputationExit.ValueAux ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.P3D

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]

omit [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)]
  [∀ i, BorelSpace (A i)] in
lemma lin (α : MixedProfile A) (F H : (∀ i, A i) → ℝ) (hF : Integrable F (profileMeasure α))
    (hFH : Integrable (fun a => F a * H a) (profileMeasure α)) (t : ℝ) :
    StageGame.expect α (fun a => F a * H a) + StageGame.expect α F * t =
      StageGame.expect α (fun a => F a * (H a + t)) := by
  unfold StageGame.expect
  rw [← integral_mul_const, ← integral_add hFH (hF.mul_const t)]
  congr 1; funext a; ring

/-- **Design lemma of Proposition 3 for countable `C`**, when `v(·, ĉ)` is positive on the
supports of `N(ĉ)`. -/
theorem design_pos (G : StageGame n A Y) (hUV : G.StandingUV)
    (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hvpos : ∀ a ∈ closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support),
      0 < G.v a chat) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ε' > ε, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ α ∈ G'.toEnv.resp (G'.toEnv.binary β cstar),
          G'.toEnv.pay α G'.toEnv.zero +
            G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' := by
  intro M ε hM hε
  have hNe : (G.toEnv.resp (PMF.pure chat)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.image_empty, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨αh, hαh⟩ := hNe
  haveI : ∀ i, Nonempty (A i) := fun i => (αh i).nonempty
  obtain ⟨hC, hu, hBu, hv, ⟨Bv, hvb⟩, hv0, hρ0, hρm⟩ := hUV
  have a0 : ∀ i, A i := fun i => Classical.arbitrary _
  have hBv : 0 ≤ Bv := (abs_nonneg _).trans (hvb a0 0 G.zero_mem)
  have hvle : ∀ a, ∀ c ∈ G.C, G.v a c ≤ Bv := fun a c hc => (le_abs_self _).trans (hvb a c hc)
  -- separator
  set K0 := closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support)
  set K1 := closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support)
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure : IsClosed K0) (isClosed_closure : IsClosed K1)
    (Set.disjoint_iff_inter_eq_empty.2 hsep)
  have hsupp0 : ∀ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support ⊆ K0 :=
    fun α hα => (Set.subset_biUnion_of_mem (u := fun α => (profileMeasure α).support) hα).trans
      subset_closure
  have hsupp1 : ∀ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support ⊆ K1 :=
    fun α hα => (Set.subset_biUnion_of_mem (u := fun α => (profileMeasure α).support) hα).trans
      subset_closure
  -- a point of `K1`, and `ĉ ≠ 0`
  have hsuppne : ((profileMeasure αh).support).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro he
    rw [Measure.support_eq_empty_iff] at he
    have := measure_univ (μ := profileMeasure αh); rw [he] at this; simp at this
  obtain ⟨a1, ha1⟩ := hsuppne
  have ha1K : a1 ∈ K1 := hsupp1 αh hαh ha1
  have hcz : (chat : ℝ) ≠ 0 := by
    intro h0
    have e : chat = G.toEnv.zero := Subtype.ext h0
    have hα0 : αh ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := by rw [← e]; exact hαh
    exact (Set.eq_empty_iff_forall_notMem.1 hsep) a1 ⟨hsupp0 αh hα0 ha1, ha1K⟩
  -- the minimum of `v(·, ĉ)` on `K1`
  have hvc : Continuous fun a : (∀ i, A i) => G.v a chat :=
    hv.comp (Continuous.prodMk_left (chat : G.C))
  obtain ⟨a2, ha2, hmin⟩ := (isClosed_closure : IsClosed K1).isCompact.exists_isMinOn
    ⟨a1, ha1K⟩ hvc.continuousOn
  set κ := G.v a2 chat with hκdef
  have hκ : 0 < κ := hvpos a2 ha2
  have hκle : ∀ a ∈ K1, κ ≤ G.v a chat := fun a ha => hmin ha
  -- constants
  set K : ℝ := M + Bv + 2 with hK
  have hKpos : 0 < K := by linarith
  set ξ : ℝ := κ / (κ + K) with hξdef
  have hξ : 0 < ξ := div_pos hκ (by linarith)
  have hξ1 : ξ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hξK : ξ * K = (1 - ξ) * κ := by
    rw [hξdef]; field_simp; ring
  set W : ℝ := Bv + K + 1 with hW
  have hWpos : 0 < W := by linarith
  set ρ : ℝ := min (ε / (2 * W)) (min (1 / (4 * (Bv + 1))) ((1 - ξ) / 2)) with hρdef
  have hρpos : 0 < ρ := lt_min (div_pos hε (by linarith))
    (lt_min (div_pos one_pos (by linarith)) (by linarith))
  have hρW : ρ ≤ ε / (2 * W) := min_le_left _ _
  have hρB : ρ ≤ 1 / (4 * (Bv + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρξ : ρ ≤ (1 - ξ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρB' : ρ * (4 * (Bv + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hρB; linarith
  set f : (∀ i, A i) → ℝ := fun a => ρ + (1 - ξ - ρ) * g a with hfdef
  have hfc : Continuous f := continuous_const.add (continuous_const.mul g.continuous)
  have hfpos : ∀ a, ρ ≤ f a := fun a => by
    have := (hg01 a).1; simp only [hfdef]; nlinarith
  have hfle : ∀ a, f a ≤ 1 - ξ := fun a => by
    have := (hg01 a).2; simp only [hfdef]; nlinarith
  have hfle' : ∀ a, f a ≤ ρ + g a := fun a => by
    have := (hg01 a).1; simp only [hfdef]; nlinarith
  -- upper hemicontinuity of `N(c)` at `c = 0`
  set G0 : StageGame n A Y := { G with f := fun a _ => f a }
  have hS0 : SA G0 ξ Bv := ⟨hξ, hξ1, hBv, hu, hv, hvb, hv0, hρ0, hρm, hρ,
    hfc.comp continuous_fst, fun a _ _ => lt_of_lt_of_le hρpos (hfpos a), fun a _ _ => hfle a⟩
  have hEg0 : ∀ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), StageGame.expect α (fun a => g a) = 0 := by
    intro α hα
    rw [expect_congr_supp α _ (fun _ => 0) K0 (hsupp0 α hα) (fun a ha => by rw [hg0 ha]; rfl)]
    simp [StageGame.expect]
  have huhc := uhc_zero hS0 (fun α => StageGame.expect α (fun a => g a))
    (expect_cont _ g.continuous) ρ (fun α hα => by
      show StageGame.expect α (fun a => g a) < ρ
      rw [hEg0 α hα]; exact hρpos)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 huhc
  obtain ⟨r, hr, hrC, hrC'⟩ := exists_avoid G.C hC (lt_min hδ (abs_pos.2 hcz))
  have hrδ : r < δ := hr.2.trans_le (min_le_left _ _)
  have hrc : r < |(chat : ℝ)| := hr.2.trans_le (min_le_right _ _)
  have hnear : ∀ c : G.C, |(c : ℝ)| ≤ r →
      ∀ α ∈ G.toEnv.resp (PMF.pure c), StageGame.expect α (fun a => g a) < ρ := by
    intro c hc α hα
    have hd : dist c (⟨0, G.zero_mem⟩ : G.C) < δ := by
      rw [Subtype.dist_eq]
      show dist (c : ℝ) 0 < δ
      rw [Real.dist_eq, sub_zero]; linarith
    exact hδP hd α hα
  -- the survival function
  set f' : (∀ i, A i) → ℝ → ℝ := fun a c => if |c| ≤ r then f a else min (f a) (K / (G.v a c + K))
    with hf'def
  set G' : StageGame n A Y := { G with f := f' } with hG'
  have hvK : ∀ a, ∀ c ∈ G.C, 0 < G.v a c + K := fun a c hc => by linarith [hv0 a c hc]
  have hf'c : Continuous fun x : (∀ j, A j) × G'.C => G'.f x.1 x.2 := by
    show Continuous fun x : (∀ j, A j) × G.C => f' x.1 x.2
    simp only [hf'def]
    refine Continuous.if_le (hfc.comp continuous_fst)
      ((hfc.comp continuous_fst).min (continuous_const.div (hv.add continuous_const)
        (fun x => (hvK x.1 x.2 x.2.2).ne')))
      (continuous_abs.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
    intro x hx
    exfalso
    rcases abs_eq (hr.1.le) |>.1 hx with h | h
    · exact hrC (h ▸ x.2.2)
    · exact hrC' (h ▸ x.2.2)
  have hf'pos : ∀ a, ∀ c ∈ G.C, 0 < f' a c := fun a c hc => by
    simp only [hf'def]
    split_ifs
    · exact lt_of_lt_of_le hρpos (hfpos a)
    · exact lt_min (lt_of_lt_of_le hρpos (hfpos a)) (div_pos hKpos (hvK a c hc))
  have hf'f : ∀ a c, f' a c ≤ f a := fun a c => by
    simp only [hf'def]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hf'le : ∀ a c, f' a c ≤ 1 - ξ := fun a c => (hf'f a c).trans (hfle a)
  have hf'0 : ∀ a, f' a 0 = f a := fun a => by
    simp only [hf'def, abs_zero, if_pos hr.1.le]
  have hf'near : ∀ a (c : ℝ), |c| ≤ r → f' a c = f a := fun a c hc => by
    simp only [hf'def, if_pos hc]
  have hf'far : ∀ a (c : ℝ), r < |c| → f' a c = min (f a) (K / (G.v a c + K)) := fun a c hc => by
    simp only [hf'def, if_neg (not_le.2 hc)]
  have hSF : G'.StandingF ξ := ⟨hξ, hf'c, fun a c hc => ⟨hf'pos a c hc, hf'le a c⟩⟩
  have hS : SA G' ξ Bv := ⟨hξ, hξ1, hBv, hu, hv, hvb, hv0, hρ0, hρm, hρ, hf'c,
    fun a c hc => hf'pos a c hc, fun a c _ => hf'le a c⟩
  -- the cap
  have hcap : ∀ a (c : G.C), r < |(c : ℝ)| → f' a c * (G.v a c + K) ≤ K := by
    intro a c hc
    rw [hf'far a c hc]
    calc min (f a) (K / (G.v a c + K)) * (G.v a c + K) ≤ K / (G.v a c + K) * (G.v a c + K) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (hvK a c c.2).le
      _ = K := div_mul_cancel₀ K (hvK a c c.2).ne'
  have hcapeq : ∀ a ∈ K1, f' a chat * (G.v a chat + K) = K := by
    intro a ha
    rw [hf'far a chat hrc]
    have hfa : f a = 1 - ξ := by simp only [hfdef]; rw [hg1 ha]; simp
    have hle : K / (G.v a chat + K) ≤ f a := by
      rw [hfa, div_le_iff₀ (hvK a chat chat.2)]
      have := hκle a ha
      nlinarith
    rw [min_eq_right hle, div_mul_cancel₀ K (hvK a chat chat.2).ne']
  -- generic expectation facts
  have hfc' : ∀ c : G'.toEnv.C, Continuous fun a : (∀ i, A i) => G'.f a c := fun c => f_cont hS c
  have hvc' : ∀ c : G'.toEnv.C, Continuous fun a : (∀ i, A i) => G'.v a c := fun c => v_cont hS c
  have hlin : ∀ α (c : G'.toEnv.C) (t : ℝ), G'.toEnv.pay α c + G'.toEnv.surv α c * t =
      StageGame.expect α (fun a => G'.f a c * (G'.v a c + t)) := fun α c t =>
    lin α _ _ (int_cont α _ (hfc' c)) (int_cont α _ ((hfc' c).mul (hvc' c))) t
  have hrv_le : ∀ α (c : G'.toEnv.C) (t : ℝ),
      G'.toEnv.pay α c + G'.toEnv.surv α c * t ≤ t → G'.toEnv.repeatedValue 1 α c ≤ t := by
    intro α c t h
    unfold Env.repeatedValue
    have := surv_lt_one hS α c
    rw [one_mul, div_le_iff₀ (by linarith)]; linarith
  have hpay_le : ∀ α (c : G'.toEnv.C), G'.toEnv.pay α c ≤ Bv * G'.toEnv.surv α c := by
    intro α c
    show StageGame.expect α (fun a => G'.f a c * G'.v a c) ≤ Bv * StageGame.expect α (fun a => G'.f a c)
    unfold StageGame.expect
    rw [← integral_const_mul]
    refine integral_mono (int_cont α _ ((hfc' c).mul (hvc' c)))
      (int_cont α _ (continuous_const.mul (hfc' c))) (fun a => ?_)
    have := hvle a c c.2
    have := hf'pos a c c.2
    show f' a c * G.v a c ≤ Bv * f' a c
    nlinarith
  have hsmall : ∀ α (c : G'.toEnv.C), G'.toEnv.surv α c ≤ 2 * ρ →
      G'.toEnv.repeatedValue 1 α c ≤ 1 := by
    intro α c hs
    unfold Env.repeatedValue
    have hs0 := surv_pos hS α c
    have hp := hpay_le α c
    have h2 : 2 * ρ ≤ 1 / 2 := by nlinarith
    rw [one_mul, div_le_one (by linarith)]
    nlinarith
  -- values
  have hVh : ∀ α ∈ G'.toEnv.resp (PMF.pure chat), G'.toEnv.repeatedValue 1 α chat = K := by
    intro α hα
    have hα' : α ∈ G.toEnv.resp (PMF.pure chat) := hα
    have h1 : G'.toEnv.pay α chat + G'.toEnv.surv α chat * K = K := by
      refine (hlin α chat K).trans ?_
      show StageGame.expect α (fun a => f' a chat * (G.v a chat + K)) = K
      rw [expect_congr_supp α _ (fun _ => K) K1 (hsupp1 α hα') (fun a ha => hcapeq a ha)]
      simp [StageGame.expect]
    unfold Env.repeatedValue
    have := surv_lt_one hS α chat
    rw [one_mul, div_eq_iff (by linarith)]; linarith
  have hLh : G'.toEnv.lowerResp 1 chat = K := by
    apply le_antisymm
    · exact (csInf_le (rv_bdd_below hS _ _) ⟨αh, hαh, rfl⟩).trans (hVh αh hαh).le
    · exact le_csInf ⟨_, αh, hαh, rfl⟩ (by rintro _ ⟨α, hα, rfl⟩; exact (hVh α hα).ge)
  have hLc : ∀ c : G'.toEnv.C, G'.toEnv.lowerResp 1 c ≤ K := by
    intro c
    obtain ⟨αc, hαc⟩ := NE.nash_nonempty (G := G') hu hBu (PMF.pure c)
    refine (csInf_le (rv_bdd_below hS _ _) ⟨αc, hαc, rfl⟩).trans ?_
    by_cases hc : |(c : ℝ)| ≤ r
    · refine (hsmall αc c ?_).trans (by linarith)
      have hE := hnear c hc αc hαc
      show StageGame.expect αc (fun a => f' a c) ≤ 2 * ρ
      have : StageGame.expect αc (fun a => f' a c) = StageGame.expect αc f := by
        congr 1; funext a; exact hf'near a c hc
      rw [this]
      have : StageGame.expect αc f ≤ StageGame.expect αc (fun a => ρ + g a) :=
        integral_mono (int_cont αc _ hfc) (int_cont αc _ (continuous_const.add g.continuous))
          (fun a => hfle' a)
      have e : StageGame.expect αc (fun a => ρ + g a) = ρ + StageGame.expect αc (fun a => g a) := by
        unfold StageGame.expect
        rw [integral_add (integrable_const _) (int_cont αc _ g.continuous)]; simp
      linarith
    · push Not at hc
      apply hrv_le
      rw [hlin]
      unfold StageGame.expect
      calc ∫ a, G'.f a c * (G'.v a c + K) ∂profileMeasure αc ≤ ∫ _a, K ∂profileMeasure αc :=
            integral_mono (int_cont αc _ ((hfc' c).mul ((hvc' c).add continuous_const)))
              (integrable_const _) (fun a => hcap a c hc)
        _ = K := by simp
  have hcs : G'.toEnv.IsLowerStackelbergAction 1 chat := fun d => (hLc d).trans hLh.ge
  have hV : G'.toEnv.lowerStackelberg 1 = K := (Vstar_eq hS hcs).trans hLh
  -- the static value
  have hN0 : ∀ α ∈ G'.toEnv.resp (PMF.pure G'.toEnv.zero), G'.toEnv.surv α G'.toEnv.zero = ρ := by
    intro α hα
    show StageGame.expect α (fun a => f' a 0) = ρ
    rw [expect_congr_supp α _ (fun _ => ρ) K0 (hsupp0 α hα) (fun a ha => by
      rw [hf'0 a]; simp only [hfdef]; rw [hg0 ha]; simp)]
    simp [StageGame.expect]
  have hU0 : G'.toEnv.upperStatic 1 ≤ 1 :=
    Real.sSup_le (by
      rintro _ ⟨α, hα, rfl⟩
      exact hsmall α _ (by rw [hN0 α hα]; linarith)) zero_le_one
  have hz : chat ≠ G'.toEnv.zero := fun h => hcz (congrArg Subtype.val h)
  have hf0fun : (fun a => G'.f a G'.toEnv.zero) = f := funext hf'0
  refine ⟨ξ, hξ, f', chat, hSF, ?_, hcs, ?_, by rw [hV]; linarith, ?_⟩
  · -- Assumption 1
    intro a m hm
    have hmax0 : ∀ d ∈ G.C, G.v a d ≤ G.v a 0 := by
      have : (0 : ℝ) ∈ {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} := by rw [hdom a]; rfl
      exact this.2
    have hfa := lt_of_lt_of_le hρpos (hfpos a)
    refine ⟨?_, hdom a⟩
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hcmax⟩
      have h1 := hcmax 0 G.zero_mem
      show c = 0
      have h2 : f' a 0 * (G.v a 0 + m) ≤ f' a c * (G.v a c + m) := h1
      rw [hf'0] at h2
      have h3 : f' a c * (G.v a c + m) ≤ f a * (G.v a c + m) :=
        mul_le_mul_of_nonneg_right (hf'f a c) (by linarith [hv0 a c hc])
      have h4 : G.v a 0 ≤ G.v a c := by
        by_contra hlt; push Not at hlt
        have : f a * (G.v a c + m) < f a * (G.v a 0 + m) := mul_lt_mul_of_pos_left (by linarith) hfa
        linarith
      have : c ∈ {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} :=
        ⟨hc, fun d hd => (hmax0 d hd).trans h4⟩
      rw [hdom a] at this; exact this
    · rintro rfl
      refine ⟨G.zero_mem, fun d hd => ?_⟩
      show f' a d * (G.v a d + m) ≤ f' a 0 * (G.v a 0 + m)
      rw [hf'0]
      calc f' a d * (G.v a d + m) ≤ f a * (G.v a d + m) :=
            mul_le_mul_of_nonneg_right (hf'f a d) (by linarith [hv0 a d hd])
        _ ≤ f a * (G.v a 0 + m) := mul_le_mul_of_nonneg_left (by linarith [hmax0 d hd]) hfa.le
  · -- strict incentive compatibility
    intro β _ r' _
    rw [hV, one_mul, one_mul]
    have hs0 := surv_pos hS r' G'.toEnv.zero
    have e1 : G'.toEnv.pay r' G'.toEnv.zero + G'.toEnv.surv r' G'.toEnv.zero * 1 =
        StageGame.expect r' (fun a => f a * (G.v a 0 + 1)) := by
      rw [hlin]; show StageGame.expect r' (fun a => f' a 0 * (G.v a 0 + 1)) = _
      congr 1; funext a; rw [hf'0]
    have e2 := hlin r' chat K
    have hlt : StageGame.expect r' (fun a => f a * (G.v a 0 + 1)) <
        StageGame.expect r' (fun a => G'.f a chat * (G'.v a chat + K)) := by
      refine int_lt r' _ _ (hfc.mul ((hvc' G'.toEnv.zero).add continuous_const))
        ((hfc' chat).mul ((hvc' chat).add continuous_const)) (fun a => ?_)
      show f a * (G.v a 0 + 1) < f' a chat * (G.v a chat + K)
      rw [hf'far a chat hrc]
      have hfa := lt_of_lt_of_le hρpos (hfpos a)
      have hv0' := hvle a 0 G.zero_mem
      have hvc0 := hv0 a chat chat.2
      have hvK' := hvK a chat chat.2
      rcases min_cases (f a) (K / (G.v a chat + K)) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        exact mul_lt_mul_of_pos_left (by linarith) hfa
      · rw [h, div_mul_cancel₀ K hvK'.ne']
        have := hfle a
        nlinarith
    have : G'.toEnv.surv r' G'.toEnv.zero * G'.toEnv.upperStatic 1 ≤
        G'.toEnv.surv r' G'.toEnv.zero * 1 := mul_le_mul_of_nonneg_left hU0 hs0.le
    linarith
  · -- low payoff near β = 0
    intro ε' hε'
    rw [hV]
    set η : ℝ := ε / (2 * W) with hη
    have hηpos : 0 < η := div_pos hε (by linarith)
    have key : ∀ α : MixedProfile A, G'.toEnv.surv α G'.toEnv.zero < ρ + η →
        G'.toEnv.pay α G'.toEnv.zero + G'.toEnv.surv α G'.toEnv.zero * K < ε' := by
      intro α hα
      have h1 := hpay_le α G'.toEnv.zero
      have hs := surv_pos hS α G'.toEnv.zero
      have e1 : G'.toEnv.surv α G'.toEnv.zero * (Bv + K) ≤ (ρ + η) * (W - 1) := by
        apply mul_le_mul hα.le (by linarith) (by linarith) (by linarith)
      have e2 : (ρ + η) * (W - 1) < ε := by
        have : ρ + η ≤ ε / W := by
          have : ε / (2 * W) + ε / (2 * W) = ε / W := by field_simp; ring
          linarith
        calc (ρ + η) * (W - 1) ≤ ε / W * (W - 1) := mul_le_mul_of_nonneg_right this (by linarith)
          _ < ε / W * W := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hWpos)
          _ = ε := div_mul_cancel₀ ε hWpos.ne'
      have e3 : G'.toEnv.pay α G'.toEnv.zero + G'.toEnv.surv α G'.toEnv.zero * K ≤
          G'.toEnv.surv α G'.toEnv.zero * (Bv + K) := by
        have : Bv * G'.toEnv.surv α G'.toEnv.zero + G'.toEnv.surv α G'.toEnv.zero * K =
            G'.toEnv.surv α G'.toEnv.zero * (Bv + K) := by ring
        linarith
      linarith
    set S' := Sset G' chat ∩ {z : ℝ × MixedProfile A | ρ + η ≤ G'.toEnv.surv z.2 G'.toEnv.zero}
    have hcl : IsClosed {z : ℝ × MixedProfile A | ρ + η ≤ G'.toEnv.surv z.2 G'.toEnv.zero} :=
      isClosed_le continuous_const ((surv_cont hS _).comp continuous_snd)
    have hcpt : IsCompact S' := (Sset_compact hS hz).inter_right hcl
    rcases S'.eq_empty_or_nonempty with he | hne
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with β hβ α hα
      apply key
      by_contra hc; push Not at hc
      have : (β, α) ∈ S' := ⟨⟨⟨hβ.1.le, hβ.2.le⟩, hα⟩, hc⟩
      rw [he] at this; exact absurd this (Set.notMem_empty _)
    · obtain ⟨z1, hz1, hmin1⟩ := hcpt.exists_isMinOn hne continuous_fst.continuousOn
      have hpos1 : 0 < z1.1 := by
        rcases lt_or_eq_of_le hz1.1.1.1 with hl | he
        · exact hl
        · exfalso
          have hr := hz1.1.2
          rw [← he] at hr
          have hb : G'.toEnv.binary 0 chat = PMF.pure G'.toEnv.zero := mixTwo_zero _ _
          rw [hb] at hr
          have := hN0 z1.2 hr
          have := hz1.2
          simp only [Set.mem_ofPred_eq] at this
          linarith
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min z1.1 1 from lt_min hpos1 one_pos)]
        with β hβ α hα
      apply key
      by_contra hc; push Not at hc
      have hmem : (β, α) ∈ S' :=
        ⟨⟨⟨hβ.1.le, hβ.2.le.trans (min_le_right _ _)⟩, hα⟩, hc⟩
      have := hmin1 hmem
      simp only [Set.mem_ofPred_eq] at this
      linarith [hβ.2, min_le_left z1.1 1]

end

end ReputationExit.P3E

open ReputationExit Filter Set Topology in
theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hvpos : ∀ a ∈ closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support),
      0 < G.v a chat) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ε' > ε, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ α ∈ G'.toEnv.resp (G'.toEnv.binary β cstar),
          G'.toEnv.pay α G'.toEnv.zero +
            G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' :=
  ReputationExit.P3E.design_pos G hUV hρ hdom chat hsep hpos hvpos
