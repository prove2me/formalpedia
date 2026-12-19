-- Prove2me | solution 1 for ReputationExit.theorem_3_converse_fail_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:35:42.638201+00:00
-- url     : https://prove2.me/submissions/196d13c2-6d90-4e33-a4fa-6e706a829bf5

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
import Theorems.hex_28.hex_dd.Thm_AGT_nash_existence

set_option autoImplicit false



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



namespace ReputationExit.ValueAuxδ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const

open Filter Topology

noncomputable section

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Equilibrium continuation value (`δ = 1`). -/
def Wg (δ : ℝ) (σ : E.Strategy) (h : E.History) : ℝ := E.contValue δ σ.long σ.short h

/-- Value of taking `c` at `h` and then following `σ`. -/
def Qg (δ : ℝ) (σ : E.Strategy) (h : E.History) (c : E.C) : ℝ :=
  E.pay (σ.short h) c + δ * ∑ y, E.survSig (σ.short h) c y * Wg E δ σ (h ++ [(y, c)])

/-- Histories containing an action other than `cstar`. -/
def Rev (cstar : E.C) (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cstar

variable {E}

lemma Rev_ext {cstar : E.C} {h : E.History} (hr : Rev E cstar h) (g : E.History) :
    Rev E cstar (h ++ g) := by
  obtain ⟨x, hx, hne⟩ := hr; exact ⟨x, List.mem_append_left _ hx, hne⟩

lemma Rev_snoc {cstar : E.C} (h : E.History) (y : Y) {c : E.C} (hc : c ≠ cstar) :
    Rev E cstar (h ++ [(y, c)]) := ⟨(y, c), by simp, hc⟩

section Bounded

variable {δ q B : ℝ} (hb : Bounds E δ q B) (hq : δ * q < 1)

include hb hq

lemma Wg_abs (σ : E.Strategy) (h : E.History) :
    |Wg E δ σ h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := cont_abs_le E hb hq _ _ h

lemma bound_nonneg : 0 ≤ ∑' t : ℕ, B * (δ * q) ^ t :=
  tsum_nonneg (fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))

lemma Qg_abs (σ : E.Strategy) (h : E.History) (c : E.C) :
    |Qg E δ σ h c| ≤ B + δ * (q * ∑' t : ℕ, B * (δ * q) ^ t) :=
  bell_abs E hb (σ.short h) (Wg E δ σ) h _ (bound_nonneg hb hq) (Wg_abs hb hq σ) c

lemma bellman_gen (σ : E.Strategy) (h : E.History) :
    Wg E δ σ h = ∑' c, (σ.long h c).toReal * Qg E δ σ h c :=
  cont_eq E hb hq σ.long σ.short h

lemma one_shot_gen (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue δ τ σ.short h ≤ E.contValue δ σ.long σ.short h)
    (h : E.History) (c : E.C) : Qg E δ σ h c ≤ Wg E δ σ h := by
  classical
  let τ : E.History → PMF E.C := fun g => if g = h then PMF.pure c else σ.long g
  have hext : ∀ y, E.contValue δ τ σ.short (h ++ [(y, c)]) = Wg E δ σ (h ++ [(y, c)]) := by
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
  have e : ∑ y, E.survSig (σ.short h) c y * E.contValue δ τ σ.short (h ++ [(y, c)]) =
      ∑ y, E.survSig (σ.short h) c y * Wg E δ σ (h ++ [(y, c)]) :=
    Finset.sum_congr rfl (fun y _ => by rw [hext y])
  rw [e] at h1
  exact h1

lemma pos_eq (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue δ τ σ.short h ≤ E.contValue δ σ.long σ.short h)
    (h : E.History) (c : E.C) (hpos : 0 < (σ.long h c).toReal) : Qg E δ σ h c = Wg E δ σ h := by
  set K := B + δ * (q * ∑' t : ℕ, B * (δ * q) ^ t)
  have hQ := Qg_abs hb hq σ h
  have hW := Wg_abs hb hq σ h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hQ c)
  set Wh := Wg E δ σ h
  have hs : Summable (fun c' => (σ.long h c').toReal * (Wh - Qg E δ σ h c')) :=
    w_summable _ _ (|Wh| + K) (fun c' => (abs_sub _ _).trans (by linarith [hQ c']))
  have hsum : ∑' c', (σ.long h c').toReal * (Wh - Qg E δ σ h c') = 0 := by
    have e1 : ∀ c', (σ.long h c').toReal * (Wh - Qg E δ σ h c') =
        (σ.long h c').toReal * Wh - (σ.long h c').toReal * Qg E δ σ h c' := fun c' => by ring
    rw [tsum_congr e1, Summable.tsum_sub (w_summable _ _ |Wh| (fun _ => le_rfl))
      (w_summable _ _ K hQ), w_const, ← bellman_gen hb hq σ h]
    ring
  have hnn : ∀ c', 0 ≤ (σ.long h c').toReal * (Wh - Qg E δ σ h c') := fun c' =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (one_shot_gen hb hq σ hseq h c'))
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 (hsum ▸ hs.hasSum)
  have := congrFun hz c
  simp only [Pi.zero_apply] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

end Bounded

section Markov

variable {δ : ℝ} {cstar : E.C} {p : ℝ} {σ : E.Strategy} {μ : E.History → ℝ}

lemma mu_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar δ p σ μ) {h : E.History}
    (hr : Rev E cstar h) : μ h = 1 :=
  belief_one E cstar p hp σ μ hm.1.2.2.2.2 h hr

lemma strat_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar δ p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') :
    σ.long g = σ.long g' ∧ σ.short g = σ.short g' :=
  hm.2 _ _ (by rw [mu_rev hp hm hg, mu_rev hp hm hg'])

lemma W_rev_const (hp : 0 < p) (hm : E.IsMarkovPerfect cstar δ p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') : Wg E δ σ g = Wg E δ σ g' := by
  unfold Wg
  exact cont_shift E δ _ _ _ _ g g'
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).1)
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).2)

end Markov

end

end ReputationExit.ValueAuxδ

namespace ReputationExit.L3δ

open ReputationExit.ValueAux ReputationExit.L3

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv δ : ℝ}

lemma boundsD (h : SA G ξ Bv) [hδ : Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] :
    Bounds G.toEnv δ (1 - ξ) Bv where
  hδ := hδ.out.1.le
  hq := (bounds h).hq
  hB := (bounds h).hB
  hss := (bounds h).hss
  hsum := (bounds h).hsum
  hpay := (bounds h).hpay

lemma hdqD (h : SA G ξ Bv) [hδ : Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] : δ * (1 - ξ) < 1 := by
  have := h.hξ; have := h.hξ1; have := hδ.out.1; have := hδ.out.2; nlinarith

lemma dpos [hδ : Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] : 0 < δ := hδ.out.1

lemma dle [hδ : Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] : δ ≤ 1 := hδ.out.2

lemma dsurv_le (h : SA G ξ Bv) [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] (α : MixedProfile A) (c : G.toEnv.C) :
    δ * G.toEnv.surv α c ≤ G.toEnv.surv α c := by
  have := (surv_pos h α c).le; have := dle (δ := δ); nlinarith

lemma dsurv_nonneg (h : SA G ξ Bv) [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] (α : MixedProfile A)
    (c : G.toEnv.C) : 0 ≤ δ * G.toEnv.surv α c :=
  mul_nonneg (dpos (δ := δ)).le (surv_pos h α c).le

lemma dsurv_lt_one (h : SA G ξ Bv) [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)] (α : MixedProfile A)
    (c : G.toEnv.C) : δ * G.toEnv.surv α c < 1 :=
  lt_of_le_of_lt (dsurv_le h α c) (surv_lt_one h α c)

end ReputationExit.L3δ



namespace ReputationExit.L3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux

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
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

/-- `Q` at a history whose children all have value `w`. -/
lemma Q_const (h : SA G ξ Bv) (σ : G.toEnv.Strategy) (g : G.toEnv.History) (c : G.toEnv.C)
    (w : ℝ) (hw : ∀ y, Wg G.toEnv δ σ (g ++ [(y, c)]) = w) :
    Qg G.toEnv δ σ g c = StageGame.expect (σ.short g) (fun a => G.f a c * (G.v a c + δ * w)) := by
  unfold Qg
  simp only [hw]
  rw [← Finset.sum_mul, ← surv_eq_sum h]
  show StageGame.expect (σ.short g) (fun a => G.f a c * G.v a c) +
    δ * (StageGame.expect (σ.short g) (fun a => G.f a c) * w) = _
  unfold StageGame.expect
  have e : (fun a => G.f a c * (G.v a c + δ * w)) =
      fun a => G.f a c * G.v a c + G.f a c * (δ * w) := by
    funext a; ring
  rw [e, integral_add (f := fun a => G.f a c * G.v a c) (g := fun a => G.f a c * (δ * w))
    (int_cont _ _ ((f_cont h c).mul (v_cont h c)))
    ((int_cont _ _ (f_cont h c)).mul_const (δ * w)), integral_mul_const]
  ring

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
    0 ≤ Wg G.toEnv δ σ g :=
  cont_nonneg G.toEnv ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) (pay_nonneg h) _ _ _

/-- After a revealing history the rational type plays `0`. -/
lemma long_rev (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) (c : G.toEnv.C) (hc : c ≠ G.toEnv.zero) : σ.long g c = 0 := by
  have hseq := hm.1.2.1
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv δ σ (g ++ [(y, d)]) = Wg G.toEnv δ σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ hseq g c hpos
  have e2 := one_shot_gen ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c)] at e1
  rw [Q_const h σ g _ _ (hw _)] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + δ * Wg G.toEnv δ σ g))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + δ * Wg G.toEnv δ σ g))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (mul_nonneg (dpos (δ := δ)).le (W_nonneg h σ g)) c hc')
  have : (G.toEnv.zero : ℝ) = 0 := rfl
  simp only [this] at hlt e2
  linarith

lemma nash_rev (hp : 0 < p) (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ)
    {g : G.toEnv.History} (hg : Rev G.toEnv cstar g) (hl : σ.long g = PMF.pure G.toEnv.zero) :
    σ.short g ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := by
  have := hm.1.2.2.1 g
  rwa [mu_rev hp hm hg, mixBelief_one, hl] at this

lemma long_rev_pure (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) {g : G.toEnv.History}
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
    G.toEnv.repeatedValue δ α c ≤ Bv / ξ := by
  unfold Env.repeatedValue
  have h1 := surv_le h α c
  have h2 := pay_abs h α c
  have hξ := h.hξ
  have h3 := dsurv_le (δ := δ) h α c
  have h4 := dsurv_nonneg (δ := δ) h α c
  rw [div_le_div_iff₀ (by linarith) hξ]
  have := (abs_le.1 h2).2
  nlinarith [pay_nonneg h α c]

lemma rv_nonneg (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 ≤ G.toEnv.repeatedValue δ α c := by
  unfold Env.repeatedValue
  exact div_nonneg (pay_nonneg h α c) (by linarith [dsurv_lt_one (δ := δ) h α c])

lemma rv_bdd_above (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddAbove ((fun r => G.toEnv.repeatedValue δ r c) '' S) :=
  ⟨Bv / ξ, by rintro _ ⟨r, -, rfl⟩; exact rv_le h r c⟩

lemma rv_bdd_below (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddBelow ((fun r => G.toEnv.repeatedValue δ r c) '' S) :=
  ⟨0, by rintro _ ⟨r, -, rfl⟩; exact rv_nonneg h r c⟩

/-- The value after a revealing history is at most `\bar V_0`. -/
lemma W_rev_le (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : Wg G.toEnv δ σ g ≤ G.toEnv.upperStatic δ := by
  have hseq := hm.1.2.1
  have hl := long_rev_pure h hA1 hp hm hg
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv δ σ (g ++ [(y, d)]) = Wg G.toEnv δ σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  have e := bellman_gen ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ g
  rw [hl, w_pure] at e
  unfold Qg at e
  simp only [hw] at e
  rw [← Finset.sum_mul, ← surv_eq_sum h] at e
  have hrv : G.toEnv.repeatedValue δ (σ.short g) G.toEnv.zero = Wg G.toEnv δ σ g := by
    unfold Env.repeatedValue
    have := dsurv_lt_one (δ := δ) h (σ.short g) G.toEnv.zero
    rw [div_eq_iff (by linarith)]; linarith
  rw [← hrv]
  exact le_csSup (rv_bdd_above h _ _) ⟨σ.short g, nash_rev hp hm hg hl, rfl⟩

end

end ReputationExit.L3δ



namespace ReputationExit.L3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

lemma lowerResp_le (h : SA G ξ Bv) (d : G.toEnv.C) : G.toEnv.lowerResp δ d ≤ Bv / ξ := by
  unfold Env.lowerResp
  rcases Set.eq_empty_or_nonempty (G.toEnv.resp (PMF.pure d)) with he | ⟨r, hr⟩
  · rw [he, Set.image_empty, Real.sInf_empty]; exact div_nonneg h.hBv h.hξ.le
  · exact (csInf_le (rv_bdd_below h d _) ⟨r, hr, rfl⟩).trans (rv_le h r d)

lemma Vstar_eq (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) :
    G.toEnv.lowerStackelberg δ = G.toEnv.lowerResp δ cstar := by
  unfold Env.lowerStackelberg
  apply le_antisymm
  · exact csSup_le ⟨_, cstar, rfl⟩ (by rintro _ ⟨d, rfl⟩; exact hcs d)
  · exact le_csSup ⟨Bv / ξ, by rintro _ ⟨d, rfl⟩; exact lowerResp_le h d⟩ ⟨cstar, rfl⟩

lemma rv_ge_Vstar (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) (r : MixedProfile A)
    (hr : r ∈ G.toEnv.resp (PMF.pure cstar)) :
    G.toEnv.lowerStackelberg δ ≤ G.toEnv.repeatedValue δ r cstar := by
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
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ)
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) (hIC : G.toEnv.StrictIC δ cstar)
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
  have h1 : G.toEnv.repeatedValue δ r G.toEnv.zero ≤ G.toEnv.upperStatic δ :=
    le_csSup (rv_bdd_above h _ _) ⟨r, hr, rfl⟩
  have h2 : G.toEnv.lowerStackelberg δ ≤ G.toEnv.repeatedValue δ r G.toEnv.zero := by
    have := rv_ge_Vstar h hcs r (hz ▸ hr); rwa [hz] at this
  have h3 := mul_pos (dpos (δ := δ)) hpos
  nlinarith

/-- Lemma 2 under `c* ≠ 0`: no action outside `{0, c*}` is ever played. -/
lemma long_other (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) (hz : cstar ≠ G.toEnv.zero)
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
  set w := Wg G.toEnv δ σ (g ++ [(y0, G.toEnv.zero)])
  have hw : ∀ (d : G.toEnv.C), d ≠ cstar → ∀ y, Wg G.toEnv δ σ (g ++ [(y, d)]) = w :=
    fun d hd y => W_rev_const hp hm (Rev_snoc g y hd) hR
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ hseq g c hpos
  have e2 := one_shot_gen ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c hcs)] at e1
  rw [Q_const h σ g _ _ (hw _ (Ne.symm hz))] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc0 (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + δ * w))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + δ * w))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (mul_nonneg (dpos (δ := δ)).le (W_nonneg h σ _)) c hc')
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
    (hse : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ) {g : G.toEnv.History}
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

lemma mu_one_p (hse : G.toEnv.IsSequentialEquilibrium cstar δ 1 σ μ) (g : G.toEnv.History) :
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

end ReputationExit.L3δ



namespace ReputationExit.L3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux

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
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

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
    Continuous (fun r : MixedProfile A => G.toEnv.repeatedValue δ r c) := by
  unfold Env.repeatedValue
  exact (pay_cont h c).div (continuous_const.sub (continuous_const.mul (surv_cont h c)))
    (fun r => by have := dsurv_lt_one (δ := δ) h r c; linarith)

/-- Uniform strict incentive compatibility margin. -/
lemma ic_margin (h : SA G ξ Bv) (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)]
    (hIC : G.toEnv.StrictIC δ cs) :
    ∃ ε0 > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cs),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) + ε0 ≤
        G.toEnv.pay r cs + δ * (G.toEnv.surv r cs * G.toEnv.lowerStackelberg δ) := by
  set gap : ℝ × MixedProfile A → ℝ := fun z =>
    (G.toEnv.pay z.2 cs + δ * (G.toEnv.surv z.2 cs * G.toEnv.lowerStackelberg δ)) -
      (G.toEnv.pay z.2 G.toEnv.zero + δ * (G.toEnv.surv z.2 G.toEnv.zero * G.toEnv.upperStatic δ))
  have hgc : Continuous gap :=
    (((pay_cont h cs).add (continuous_const.mul ((surv_cont h cs).mul continuous_const))).sub
      ((pay_cont h _).add (continuous_const.mul ((surv_cont h _).mul continuous_const)))).comp
      continuous_snd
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
    (hcs : G.toEnv.IsLowerStackelbergAction δ cs) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ η0 > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, 1 - η0 ≤ β → ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cs),
      G.toEnv.lowerStackelberg δ - ε' ≤ G.toEnv.repeatedValue δ r cs := by
  set S' := Sset G cs ∩ {z | G.toEnv.repeatedValue δ z.2 cs ≤ G.toEnv.lowerStackelberg δ - ε'}
  have hcl : IsClosed {z : ℝ × MixedProfile A |
      G.toEnv.repeatedValue δ z.2 cs ≤ G.toEnv.lowerStackelberg δ - ε'} :=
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

end ReputationExit.L3δ



namespace ReputationExit.SEδ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3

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

variable {R Y : Type*} [Fintype Y] {E : Env R Y} {δ : ℝ}

/-- A bounded function `W` that satisfies the Bellman equation of `σ` and dominates all one-shot
deviations is the value of `σ`, and `σ.long` is sequentially rational. -/
lemma verify_seq {q B : ℝ} (hb : Bounds E δ q B) (hq : δ * q < 1) (σ : E.Strategy)
    (W : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h, |W h| ≤ K)
    (heq : ∀ h, W h = ∑' c, (σ.long h c).toReal * (E.pay (σ.short h) c +
      δ * ∑ y, E.survSig (σ.short h) c y * W (h ++ [(y, c)])))
    (hone : ∀ h c, E.pay (σ.short h) c +
      δ * ∑ y, E.survSig (σ.short h) c y * W (h ++ [(y, c)]) ≤ W h) :
    (∀ h, E.contValue δ σ.long σ.short h = W h) ∧
      ∀ h (τ : E.History → PMF E.C),
        E.contValue δ τ σ.short h ≤ E.contValue δ σ.long σ.short h := by
  have hval : ∀ h, E.contValue δ σ.long σ.short h = W h := fun h =>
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

end ReputationExit.SEδ



namespace ReputationExit.P3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SEδ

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
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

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
    G.toEnv.pay α c + δ * (G.toEnv.surv α c * G.toEnv.repeatedValue δ α c) =
      G.toEnv.repeatedValue δ α c := by
  unfold Env.repeatedValue
  have := dsurv_lt_one (δ := δ) h α c
  have hne : (1 : ℝ) - δ * G.toEnv.surv α c ≠ 0 := by linarith
  field_simp
  ring

lemma sum_const_W (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) (w : ℝ) :
    ∑ y, G.toEnv.survSig α c y * w = G.toEnv.surv α c * w := by
  rw [← Finset.sum_mul, ← surv_eq_sum h]

lemma upperStatic_ge (h : SA G ξ Bv) (α : MixedProfile A)
    (hα : α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) :
    G.toEnv.repeatedValue δ α G.toEnv.zero ≤ G.toEnv.upperStatic δ :=
  le_csSup (rv_bdd_above h _ _) ⟨α, hα, rfl⟩

lemma Vstar_nonneg (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) : 0 ≤ G.toEnv.lowerStackelberg δ := by
  rw [Vstar_eq h hcs]
  unfold Env.lowerResp
  rcases Set.eq_empty_or_nonempty (G.toEnv.resp (PMF.pure cstar)) with he | hne
  · rw [he, Set.image_empty, Real.sInf_empty]
  · exact le_csInf (hne.image _) (by rintro _ ⟨r, -, rfl⟩; exact rv_nonneg h r cstar)

/-- Strict IC forces `c* ≠ 0` once `N(0) ≠ ∅`. -/
lemma cstar_ne_zero' (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) (hIC : G.toEnv.StrictIC δ cstar)
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) :
    cstar ≠ G.toEnv.zero := by
  intro hz
  have hb : G.toEnv.binary 0 cstar = PMF.pure G.toEnv.zero := by
    unfold Env.binary; rw [hz, binary_zero_zero]
  have := hIC 0 ⟨le_refl 0, zero_le_one⟩ α0 (by rw [hb]; exact hα0)
  rw [hz] at this
  have hs := mul_pos (dpos (δ := δ)) (surv_pos h α0 G.toEnv.zero)
  have h1 : G.toEnv.upperStatic δ < G.toEnv.lowerStackelberg δ := by nlinarith
  have h2 : G.toEnv.lowerStackelberg δ ≤ G.toEnv.repeatedValue δ α0 G.toEnv.zero := by
    rw [Vstar_eq h hcs, hz]
    exact csInf_le (rv_bdd_below h _ _) ⟨α0, hα0, rfl⟩
  have h3 := upperStatic_ge (δ := δ) h α0 hα0
  linarith

/-- The key deviation bound used in both constructions: at `α* ∈ N(c*)`, deviating from `c*`
into a punishment phase worth `rv(α₀,0)` is strictly worse than `V_*`-continuation at `c*`. -/
lemma dev_lt (h : SA G ξ Bv) (hA1 : G.Assumption1) {cstar : G.toEnv.C}
    (hz : cstar ≠ G.toEnv.zero) (hIC : G.toEnv.StrictIC δ cstar)
    (αs : MixedProfile A) (hαs : αs ∈ G.toEnv.resp (PMF.pure cstar))
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero)) (c : G.toEnv.C)
    (V : ℝ) (hV : G.toEnv.lowerStackelberg δ ≤ V) :
    G.toEnv.pay αs c + δ * (G.toEnv.surv αs c * G.toEnv.repeatedValue δ α0 G.toEnv.zero) <
      G.toEnv.pay αs cstar + δ * (G.toEnv.surv αs cstar * V) := by
  have hm := mul_nonneg (dpos (δ := δ)).le (rv_nonneg (δ := δ) h α0 G.toEnv.zero)
  have h1 := A1_int h hA1 αs c _ hm
  have hd := dpos (δ := δ)
  have h2 := upperStatic_ge (δ := δ) h α0 hα0
  have hs0 := surv_pos h αs G.toEnv.zero
  have hss := surv_pos h αs cstar
  have hb : G.toEnv.binary 1 cstar = PMF.pure cstar := by
    unfold Env.binary; exact mixTwo_one _ _ hz
  have h3 := hIC 1 ⟨zero_le_one, le_refl 1⟩ αs (by rw [hb]; exact hαs)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hd hs0).le
  have h5 := mul_le_mul_of_nonneg_left hV (mul_pos hd hss).le
  nlinarith

end

end ReputationExit.P3δ



namespace ReputationExit.P3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SEδ

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

/-- Payoffs of sequential equilibria are bounded above. -/
lemma seq_bdd {ξ Bv : ℝ} (h : SA G ξ Bv) (cstar : G.toEnv.C) (p : ℝ) :
    BddAbove (G.toEnv.seqPayoffs cstar δ p) := by
  refine ⟨∑' t : ℕ, Bv * (δ * (1 - ξ)) ^ t, ?_⟩
  rintro x ⟨σ, μ, -, rfl⟩
  exact (le_abs_self _).trans (cont_abs_le G.toEnv ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) _ _ _)

lemma seq_bdd_below {ξ Bv : ℝ} (h : SA G ξ Bv) (cstar : G.toEnv.C) (p : ℝ) :
    BddBelow (G.toEnv.seqPayoffs cstar δ p) := by
  refine ⟨0, ?_⟩
  rintro x ⟨σ, μ, -, rfl⟩
  exact cont_nonneg G.toEnv ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) (pay_nonneg h) _ _ _

open Classical in
/-- **Pooling equilibrium.** -/
theorem pooling [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcs : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hIC : G.toEnv.StrictIC δ cstar) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (G.toEnv.seqPayoffs cstar δ p).Nonempty ∧
      G.toEnv.lowerStackelberg δ ≤ G.toEnv.upperSeq cstar δ p := by
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  obtain ⟨α0, hα0⟩ := NE.nash_nonempty hu hB (PMF.pure G.toEnv.zero)
  obtain ⟨αs, hαs⟩ := NE.nash_nonempty hu hB (PMF.pure cstar)
  have hz : cstar ≠ G.toEnv.zero := cstar_ne_zero' hS hcs hIC α0 hα0
  obtain ⟨ν, hν⟩ := exists_full hG.1.1 G.zero_mem
  set Vp := G.toEnv.repeatedValue δ αs cstar
  set V0 := G.toEnv.repeatedValue δ α0 G.toEnv.zero
  let Cl : G.toEnv.History → Prop := fun h => ∀ x ∈ h, x.2 = cstar
  let σ : G.toEnv.Strategy :=
    ⟨fun h => if Cl h then PMF.pure cstar else PMF.pure G.toEnv.zero,
     fun h => if Cl h then αs else α0⟩
  let μ : G.toEnv.History → ℝ := fun h => if Cl h then p else 1
  let W : G.toEnv.History → ℝ := fun h => if Cl h then Vp else V0
  have cl_snoc : ∀ h y, Cl h → Cl (h ++ [(y, cstar)]) := by
    intro h y hh x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hh x hx
    · simp at hx; rw [hx]
  have ncl_snoc : ∀ h y c, (¬ Cl h ∨ c ≠ cstar) → ¬ Cl (h ++ [(y, c)]) := by
    intro h y c hc hcl
    rcases hc with hc | hc
    · exact hc (fun x hx => hcl x (List.mem_append_left _ hx))
    · exact hc (hcl (y, c) (by simp))
  have hVs : G.toEnv.lowerStackelberg δ ≤ Vp := rv_ge_Vstar hS hcs αs hαs
  -- sequential rationality
  have hW : ∀ h, |W h| ≤ |Vp| + |V0| := by
    intro h; simp only [W]; split_ifs
    · linarith [abs_nonneg V0]
    · linarith [abs_nonneg Vp]
  have heq : ∀ h, W h = ∑' c, (σ.long h c).toReal * (G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)])) := by
    intro h
    by_cases hh : Cl h
    · simp only [σ, if_pos hh]
      rw [w_pure]
      have : ∀ y, W (h ++ [(y, cstar)]) = Vp := fun y => by simp only [W, if_pos (cl_snoc h y hh)]
      simp only [this, one_mul, sum_const_W hS, W, if_pos hh]
      exact (rv_fix hS αs cstar).symm
    · simp only [σ, if_neg hh]
      rw [w_pure]
      have : ∀ y, W (h ++ [(y, G.toEnv.zero)]) = V0 := fun y => by
        simp only [W, if_neg (ncl_snoc h y _ (Or.inl hh))]
      simp only [this, one_mul, sum_const_W hS, W, if_neg hh]
      exact (rv_fix hS α0 G.toEnv.zero).symm
  have hone : ∀ h c, G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)]) ≤ W h := by
    intro h c
    by_cases hh : Cl h
    · simp only [σ, if_pos hh, W]
      by_cases hc : c = cstar
      · subst hc
        simp only [if_pos (cl_snoc h _ hh), one_mul, sum_const_W hS, if_pos hh]
        exact (rv_fix hS αs _).le
      · simp only [if_neg (ncl_snoc h _ c (Or.inr hc)), one_mul, sum_const_W hS, if_pos hh]
        have := dev_lt hS hA1 hz hIC αs hαs α0 hα0 c Vp hVs
        rw [rv_fix hS αs cstar] at this
        exact this.le
    · simp only [σ, if_neg hh, W]
      simp only [if_neg (ncl_snoc h _ c (Or.inl hh)), one_mul, sum_const_W hS, if_neg hh]
      have := A1_int hS hA1 α0 c (δ * V0) (mul_nonneg (dpos (δ := δ)).le (rv_nonneg (δ := δ) hS _ _))
      have e := rv_fix (δ := δ) hS α0 G.toEnv.zero
      linarith
  obtain ⟨hval, hseq⟩ := verify_seq ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ W (|Vp| + |V0|)
    (by positivity) hW heq hone
  -- the equilibrium
  have hSE : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ := by
    refine ⟨fun h => ?_, hseq, fun h => ?_, fun h hu' => ?_, ?_⟩
    · simp only [μ]; split_ifs
      · exact ⟨hp.1.le, hp.2.le⟩
      · exact ⟨zero_le_one, le_refl 1⟩
    · by_cases hh : Cl h
      · simp only [σ, μ, if_pos hh, mixBelief_pure_self]; exact hαs
      · simp only [σ, μ, if_neg hh, mixBelief_one]; exact hα0
    · by_cases hh : Cl h
      · simp only [μ, if_pos hh]
        have hpre : ∀ s : Fin h.length, σ.long (h.take s) = Env.committed cstar (h.take s) := by
          intro s
          have : Cl (h.take s) := fun x hx => hh x (List.mem_of_mem_take hx)
          simp only [σ, if_pos this, Env.committed]
        have hH : G.toEnv.histProb σ.long σ.short h =
            G.toEnv.histProb (Env.committed cstar) σ.short h := by
          unfold Env.histProb Env.stepProb
          exact Finset.prod_congr rfl (fun s _ => by rw [hpre s])
        unfold Env.bayes
        unfold Env.uncondProb at hu' ⊢
        rw [hH] at hu' ⊢
        have : G.toEnv.histProb (Env.committed cstar) σ.short h ≠ 0 := by
          intro h0; rw [h0] at hu'; simp at hu'
        field_simp
        ring
      · simp only [μ, if_neg hh]
        obtain ⟨x, hx, hne⟩ : ∃ x ∈ h, x.2 ≠ cstar := by
          by_contra hc; push Not at hc; exact hh hc
        exact (bayes_one p σ cstar h x hx hne hu').symm
    · refine ⟨fun k h => trem (ew k) (σ.long h) ν, fun k h c => trem_pos _ ν hν k c,
        fun h c => trem_tendsto _ ν c, fun h => ?_⟩
      by_cases hh : Cl h
      · simp only [μ, if_pos hh]
        have hL := lik_tendsto' (fun k h => trem (ew k) (σ.long h) ν) σ.long
          (fun h c => trem_tendsto _ ν c) h
        have hL1 : G.toEnv.actionLik σ.long h = 1 := by
          unfold Env.actionLik
          apply Finset.prod_eq_one
          intro s _
          have hcl : Cl (h.take s) := fun x hx => hh x (List.mem_of_mem_take hx)
          have hx := hh _ (List.get_mem h s)
          simp only [σ, if_pos hcl, hx, PMF.pure_apply, if_true, ENNReal.toReal_one]
        rw [hL1] at hL
        unfold Env.actionPosterior
        simp only [lik_committed_one cstar h hh, mul_one]
        have hlim : Tendsto (fun k => p * G.toEnv.actionLik (fun h => trem (ew k) (σ.long h) ν) h /
            (p * G.toEnv.actionLik (fun h => trem (ew k) (σ.long h) ν) h + (1 - p))) atTop
            (𝓝 (p * 1 / (p * 1 + (1 - p)))) :=
          (hL.const_mul p).div ((hL.const_mul p).add_const (1 - p))
            (by rw [mul_one]; linarith [hp.1, hp.2] : p * 1 + (1 - p) ≠ 0)
        rwa [show p * 1 / (p * 1 + (1 - p)) = p by field_simp; ring] at hlim
      · simp only [μ, if_neg hh]
        obtain ⟨x, hx, hne⟩ : ∃ x ∈ h, x.2 ≠ cstar := by
          by_contra hc; push Not at hc; exact hh hc
        refine tendsto_const_nhds.congr (fun k => ?_)
        exact (post_one p hp.1 _ (fun g c => trem_pos _ ν hν k c) cstar h x hx hne).symm
  have hpay : G.toEnv.eqPayoff δ σ = Vp := by
    unfold Env.eqPayoff
    rw [hval []]
    simp only [W]
    rw [if_pos (fun x hx => absurd hx (List.not_mem_nil))]
  refine ⟨⟨_, σ, μ, hSE, rfl⟩, ?_⟩
  exact hVs.trans (le_csSup (seq_bdd hS cstar p) ⟨σ, μ, hSE, hpay.symm⟩ |>.trans_eq' hpay.symm
    |> fun h => by rw [hpay] at h; exact h)

end

end ReputationExit.P3δ



namespace ReputationExit.P3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SEδ

noncomputable section

lemma mixBelief_pure_zero {C : Set ℝ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (z c : C)
    (hz : c ≠ z) : mixBelief p (PMF.pure z) c = mixTwo (1 - p) c z := by
  ext x
  rw [mixBelief_apply', mixTwo_apply, clip_of' hp.1.le hp.2.le,
    clip_of' (by linarith [hp.2]) (by linarith [hp.1])]
  simp only [PMF.pure_apply, sub_sub_cancel]
  by_cases hx : x = c
  · subst hx; simp [hz]
  · by_cases hxz : x = z
    · subst hxz; simp [hx, add_comm]
    · simp [hx, hxz]

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

/-- A minimizer of the repeated value over `N(c*)` attains `V_*`. -/
lemma exists_min {ξ Bv : ℝ} (h : SA G ξ Bv) [∀ i, Nonempty (A i)] {cstar : G.toEnv.C}
    (hz : cstar ≠ G.toEnv.zero) (hcs : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hne : (G.toEnv.resp (PMF.pure cstar)).Nonempty) :
    ∃ αm ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ αm cstar = G.toEnv.lowerStackelberg δ := by
  have hb : G.toEnv.binary 1 cstar = PMF.pure cstar := by
    unfold Env.binary; exact mixTwo_one _ _ hz
  have hset : G.toEnv.resp (PMF.pure cstar) =
      ⋂ i, {r : MixedProfile A | Phi G cstar i ((1 : ℝ), r) = 0} := by
    ext r
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    have := nash_iff_Phi h hz ((1 : ℝ), r)
    simp only at this
    rw [hb] at this
    exact this
  have hcl : IsClosed (G.toEnv.resp (PMF.pure cstar)) := by
    rw [hset]
    exact isClosed_iInter (fun i => isClosed_eq ((Phi_cont h hz i).comp
      (continuous_const.prodMk continuous_id)) continuous_const)
  obtain ⟨αm, hαm, hmin⟩ := hcl.isCompact.exists_isMinOn hne (rv_cont (δ := δ) h cstar).continuousOn
  refine ⟨αm, hαm, ?_⟩
  rw [Vstar_eq h hcs]
  unfold Env.lowerResp
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hmin hr)
  · exact csInf_le (rv_bdd_below h _ _) ⟨αm, hαm, rfl⟩

end

end ReputationExit.P3δ



namespace ReputationExit.C3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.SEδ ReputationExit.P3δ

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]
    {cstar : G.toEnv.C} {p : ℝ} {σ : G.toEnv.Strategy} {μ : G.toEnv.History → ℝ}

lemma lik_snoc' {R Y : Type*} (E : Env R Y) (τ : E.History → PMF E.C) (g : E.History)
    (x : Y × E.C) : E.actionLik τ (g ++ [x]) = E.actionLik τ g * (τ g x.2).toReal := by
  have key : ∀ l : E.History, E.actionLik τ l =
      ∏ s ∈ Finset.range l.length, (τ (l.take s) (l.getD s x).2).toReal := by
    intro l
    unfold Env.actionLik
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    rw [List.getD_eq_getElem _ _ s.2]
    rfl
  rw [key, key, List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl (fun s hs => ?_)
    rw [Finset.mem_range] at hs
    rw [List.take_append_of_le_length hs.le, List.getD_append _ _ _ _ hs]
  · rw [List.take_left' rfl]
    simp

lemma lik_nil (τ : G.toEnv.History → PMF G.toEnv.C) : G.toEnv.actionLik τ [] = 1 := by
  unfold Env.actionLik; simp

/-- At a revealing history of a Markov perfect equilibrium the continuation value is at least the
lowest static Nash payoff. -/
lemma W_rev_ge (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : G.toEnv.lowerStatic δ ≤ Wg G.toEnv δ σ g := by
  have hl := long_rev_pure h hA1 hp hm hg
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv δ σ (g ++ [(y, d)]) = Wg G.toEnv δ σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  have e := bellman_gen ((boundsD (δ := δ) h)) ((hdqD (δ := δ) h)) σ g
  rw [hl, w_pure] at e
  unfold Qg at e
  simp only [hw] at e
  rw [← Finset.sum_mul, ← surv_eq_sum h] at e
  have hrv : G.toEnv.repeatedValue δ (σ.short g) G.toEnv.zero = Wg G.toEnv δ σ g := by
    unfold Env.repeatedValue
    have := dsurv_lt_one (δ := δ) h (σ.short g) G.toEnv.zero
    rw [div_eq_iff (by linarith)]; linarith
  rw [← hrv]
  exact csInf_le (rv_bdd_below h _ _) ⟨σ.short g, nash_rev hp hm hg hl, rfl⟩

/-- If the rational type pools on `c*` at the initial history of a Markov perfect equilibrium,
then it pools at every clean history, with the same short-run play. -/
lemma pool_clean (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ)
    (h0 : σ.long [] = PMF.pure cstar) :
    ∀ g, Clean cstar g → G.toEnv.actionLik σ.long g = 1 ∧ σ.long g = σ.long [] ∧
      σ.short g = σ.short [] := by
  intro g
  induction g using List.reverseRecOn with
  | nil => intro _; exact ⟨lik_nil _, rfl, rfl⟩
  | append_singleton g' x ih =>
    intro hc
    have hc' : Clean cstar g' := fun z hz => hc z (List.mem_append_left _ hz)
    have hx : x.2 = cstar := hc x (by simp)
    obtain ⟨hL, hl, -⟩ := ih hc'
    have hL' : G.toEnv.actionLik σ.long (g' ++ [x]) = 1 := by
      rw [lik_snoc', hL, hl, h0, hx, PMF.pure_apply, if_pos rfl]; simp
    have hμ : μ (g' ++ [x]) = μ [] := by
      rw [mu_clean hp hm.1 hc, mu_clean hp hm.1 (fun z hz => by simp at hz), hL', lik_nil]
    obtain ⟨a, b⟩ := hm.2 _ _ hμ
    exact ⟨hL', a, b⟩

/-- **Theorem 1, converse, third case** (first step of the paper's argument): if incentive
compatibility fails at `β = 1` against the pooling continuation, then no Markov perfect
equilibrium has the rational type imitate `c*` for sure at the start; it reveals itself with
positive probability in the first period. -/
theorem no_pooling (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    σ.long [] G.toEnv.zero ≠ 0 := by
  haveI : ∀ i, Nonempty (A i) := fun i => ProbabilityMeasure.nonempty (σ.short [] i)
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  -- `c* ≠ 0`
  have hz : cstar ≠ G.toEnv.zero := by
    intro hz
    obtain ⟨r, hr⟩ := NE.nash_nonempty hu hB (PMF.pure G.toEnv.zero)
    have h1 := hfail r (hz ▸ hr)
    rw [hz] at h1
    have h2 : G.toEnv.lowerStatic δ ≤ G.toEnv.repeatedValue δ r G.toEnv.zero :=
      csInf_le (rv_bdd_below hS _ _) ⟨r, hr, rfl⟩
    have h3 := rv_fix (δ := δ) hS r G.toEnv.zero
    have h4 := mul_nonneg (dpos (δ := δ)).le (surv_pos hS r G.toEnv.zero).le
    nlinarith
  intro h00
  -- the rational type pools on `c*` at the start
  have h0 : σ.long [] = PMF.pure cstar := by
    have hoth : ∀ c, c ≠ cstar → σ.long [] c = 0 := by
      intro c hc
      by_cases hc0 : c = G.toEnv.zero
      · rw [hc0]; exact h00
      · exact long_other hS hA1 hp.1 hm hz [] c hc0 hc
    ext c
    by_cases hc : c = cstar
    · subst hc
      rw [PMF.pure_apply, if_pos rfl]
      have := (σ.long []).tsum_coe
      rw [tsum_eq_single c (fun d hd => hoth d hd)] at this
      exact this
    · rw [hoth c hc, PMF.pure_apply, if_neg hc]
  have hpool := pool_clean hp hm h0
  have hseq := hm.1.2.1
  -- the continuation value is the same at every clean history
  have hWc : ∀ g, Clean cstar g → Wg G.toEnv δ σ g = Wg G.toEnv δ σ [] := by
    intro g hg
    unfold Wg
    have key : ∀ k : G.toEnv.History, σ.long (g ++ k) = σ.long ([] ++ k) ∧
        σ.short (g ++ k) = σ.short ([] ++ k) := by
      intro k
      by_cases hk : Clean cstar k
      · have hgk : Clean cstar (g ++ k) := by
          intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hg z hz
          · exact hk z hz
        obtain ⟨-, a1, b1⟩ := hpool _ hgk
        obtain ⟨-, a2, b2⟩ := hpool _ (by simpa using hk)
        exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
      · have hr : Rev G.toEnv cstar k := by
          by_contra hr'
          exact hk (fun z hz => by
            by_contra hne
            exact hr' ⟨z, hz, hne⟩)
        have hr1 : Rev G.toEnv cstar (g ++ k) := by
          obtain ⟨z, hz, hne⟩ := hr
          exact ⟨z, List.mem_append_right _ hz, hne⟩
        have hr2 : Rev G.toEnv cstar ([] ++ k) := by simpa using hr
        exact strat_rev hp.1 hm hr1 hr2
    exact cont_shift G.toEnv δ σ.long σ.long σ.short σ.short g []
      (fun k => (key k).1) (fun k => (key k).2)
  set w := Wg G.toEnv δ σ []
  set a := σ.short []
  -- `a ∈ N(c*)`
  have ha : a ∈ G.toEnv.resp (PMF.pure cstar) := by
    have := hm.1.2.2.1 []
    rwa [h0, mixBelief_pure_self] at this
  -- Bellman equation at the start: `w = rv(a, c*)`
  have hbell := bellman_gen ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ []
  rw [h0, w_pure] at hbell
  have hwc : ∀ y, Wg G.toEnv δ σ ([] ++ [(y, cstar)]) = w :=
    fun y => hWc _ (fun z hz => by simp at hz; rw [hz])
  have hQc : Qg G.toEnv δ σ [] cstar = G.toEnv.pay a cstar + δ * (G.toEnv.surv a cstar * w) := by
    unfold Qg
    simp only [hwc]
    rw [sum_const_W hS]
  rw [hQc] at hbell
  change w = _ at hbell
  have hrv : G.toEnv.repeatedValue δ a cstar = w := by
    unfold Env.repeatedValue
    have := dsurv_lt_one (δ := δ) hS a cstar
    rw [div_eq_iff (by linarith)]; linarith
  -- deviation to `0` at the start
  obtain ⟨y0⟩ : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have e := surv_eq_sum hS a cstar
    have h1 := surv_pos hS a cstar
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e
    linarith
  have hR0 : Rev G.toEnv cstar ([] ++ [(y0, G.toEnv.zero)]) := Rev_snoc [] y0 (Ne.symm hz)
  set w1 := Wg G.toEnv δ σ ([] ++ [(y0, G.toEnv.zero)])
  have hw1 : ∀ y, Wg G.toEnv δ σ ([] ++ [(y, G.toEnv.zero)]) = w1 :=
    fun y => W_rev_const hp.1 hm (Rev_snoc [] y (Ne.symm hz)) hR0
  have hdev := one_shot_gen ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ hseq [] G.toEnv.zero
  have hQ0 : Qg G.toEnv δ σ [] G.toEnv.zero =
      G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w1) := by
    unfold Qg
    simp only [hw1]
    rw [sum_const_W hS]
  rw [hQ0] at hdev
  have hL := W_rev_ge hS hA1 hp.1 hm hR0
  have hf := hfail a ha
  have hs := mul_nonneg (dpos (δ := δ)).le (surv_pos hS a G.toEnv.zero).le
  have h5 := mul_le_mul_of_nonneg_left hL hs
  change G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w1) ≤ w at hdev
  nlinarith

end

end ReputationExit.C3δ



namespace ReputationExit.CVδ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SEδ ReputationExit.P3δ

noncomputable section

lemma mixTwo_zero' {C : Set ℝ} (c d : C) (hcd : c ≠ d) : mixTwo 0 c d = PMF.pure d := by
  ext x
  rw [mixTwo_apply, PMF.pure_apply]
  have : clip01 0 = 0 := by simp [clip01]
  rw [this]
  by_cases hx : x = d
  · subst hx; simp [Ne.symm hcd]
  · simp [hx]

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]


lemma binary_zero' {cs : G.toEnv.C} (hz : cs ≠ G.toEnv.zero) :
    G.toEnv.binary 0 cs = PMF.pure G.toEnv.zero := mixTwo_zero' _ _ hz

lemma nash_closed (h : SA G ξ Bv) [∀ i, Nonempty (A i)] {cs : G.toEnv.C}
    (hz : cs ≠ G.toEnv.zero) (β : ℝ) : IsClosed (G.toEnv.resp (G.toEnv.binary β cs)) := by
  have hset : G.toEnv.resp (G.toEnv.binary β cs) =
      ⋂ i, {r : MixedProfile A | Phi G cs i (β, r) = 0} := by
    ext r
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact nash_iff_Phi h hz (β, r)
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_eq ((Phi_cont h hz i).comp
    (continuous_const.prodMk continuous_id)) continuous_const)

/-- Upper hemicontinuity at `β = 0`: a strict continuous inequality on `N(0)` persists on
`N(β c)` for all small `β`. -/
lemma near_zero (h : SA G ξ Bv) {cs : G.toEnv.C} (hz : cs ≠ G.toEnv.zero) [∀ i, Nonempty (A i)]
    (Φ : MixedProfile A → ℝ) (hΦ : Continuous Φ) (m : ℝ)
    (h0 : ∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), Φ r < m) :
    ∃ η > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≤ η → ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cs),
      Φ r < m := by
  set S' := Sset G cs ∩ {z | m ≤ Φ z.2}
  have hcl : IsClosed {z : ℝ × MixedProfile A | m ≤ Φ z.2} :=
    isClosed_le continuous_const (hΦ.comp continuous_snd)
  have hcpt : IsCompact S' := (Sset_compact h hz).inter_right hcl
  rcases S'.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun β hβ _ r hr => ?_⟩
    by_contra hc; push Not at hc
    have : (β, r) ∈ S' := ⟨⟨hβ, hr⟩, hc⟩
    rw [he] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨z1, hz1, hmin⟩ := hcpt.exists_isMinOn hne continuous_fst.continuousOn
    have hpos : 0 < z1.1 := by
      rcases lt_or_eq_of_le hz1.1.1.1 with hl | he
      · exact hl
      · exfalso
        have hr := hz1.1.2
        rw [← he, binary_zero' hz] at hr
        have := h0 _ hr
        have := hz1.2
        simp only [Set.mem_ofPred_eq] at this
        linarith
    refine ⟨z1.1 / 2, by linarith, fun β hβ hb r hr => ?_⟩
    by_contra hc; push Not at hc
    have hmem : (β, r) ∈ S' := ⟨⟨hβ, hr⟩, hc⟩
    have := hmin hmem
    simp only [Set.mem_ofPred_eq] at this
    linarith

/-- A best static Nash profile at `0` attains `\bar V_0`. -/
lemma exists_max (hG : G.Standing) (h : SA G ξ Bv) [∀ i, Nonempty (A i)] {cs : G.toEnv.C}
    (hz : cs ≠ G.toEnv.zero) :
    ∃ α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
      G.toEnv.repeatedValue δ α0 G.toEnv.zero = G.toEnv.upperStatic δ := by
  have hne := NE.nash_nonempty hG.1.2.1 hG.1.2.2.1 (PMF.pure G.toEnv.zero)
  have hcl : IsClosed (G.toEnv.resp (PMF.pure G.toEnv.zero)) := by
    have := nash_closed h hz 0; rwa [binary_zero' hz] at this
  obtain ⟨α0, hα0, hmax⟩ := hcl.isCompact.exists_isMaxOn hne (rv_cont (δ := δ) h G.toEnv.zero).continuousOn
  refine ⟨α0, hα0, ?_⟩
  unfold Env.upperStatic Env.upperResp
  apply le_antisymm
  · exact le_csSup (rv_bdd_above h _ _) ⟨α0, hα0, rfl⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hmax hr)

open Classical in
/-- **Separating Markov equilibrium** (proof of Theorem 1, converse, first case): the rational
type reveals itself by playing `0` at the start; afterwards play is `(c*, α_m)` while only `c*`
has been seen and static Nash `(0, α_0)` otherwise. -/
theorem separating [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcs : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hz : cstar ≠ G.toEnv.zero) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (αr : MixedProfile A) (hαr : αr ∈ G.toEnv.resp (G.toEnv.binary (1 - p) cstar))
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero))
    (hhold : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero) ≤
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hIC0 : G.toEnv.pay αr cstar + δ * (G.toEnv.surv αr cstar * G.toEnv.lowerStackelberg δ) ≤
      G.toEnv.pay αr G.toEnv.zero + δ * (G.toEnv.surv αr G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero)) :
    ∃ σ μ, G.toEnv.IsMarkovPerfect cstar δ p σ μ ∧
      G.toEnv.eqPayoff δ σ = G.toEnv.pay αr G.toEnv.zero + δ * (G.toEnv.surv αr G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero) := by
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  obtain ⟨αm, hαm, hαmV⟩ := exists_min hS hz hcs (NE.nash_nonempty hu hB (PMF.pure cstar))
  obtain ⟨ν, hν⟩ := exists_full hG.1.1 G.zero_mem
  set Vs := G.toEnv.lowerStackelberg δ
  set V0 := G.toEnv.repeatedValue δ α0 G.toEnv.zero
  set Wr := G.toEnv.pay αr G.toEnv.zero + δ * (G.toEnv.surv αr G.toEnv.zero * V0)
  have hV00 : 0 ≤ V0 := rv_nonneg hS _ _
  let Cl : G.toEnv.History → Prop := fun h => ∀ x ∈ h, x.2 = cstar
  let σ : G.toEnv.Strategy :=
    ⟨fun h => if h = [] then PMF.pure G.toEnv.zero else
      if Cl h then PMF.pure cstar else PMF.pure G.toEnv.zero,
     fun h => if h = [] then αr else if Cl h then αm else α0⟩
  let μ : G.toEnv.History → ℝ := fun h => if h = [] then p else if Cl h then 0 else 1
  let W : G.toEnv.History → ℝ := fun h => if h = [] then Wr else if Cl h then Vs else V0
  have snoc_ne : ∀ h (x : Y × G.toEnv.C), h ++ [x] ≠ [] := fun h x => by simp
  have cl_snoc : ∀ h y, Cl h → Cl (h ++ [(y, cstar)]) := by
    intro h y hc x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hc x hx
    · simp at hx; rw [hx]
  have ncl_snoc : ∀ h y c, (¬ Cl h ∨ c ≠ cstar) → ¬ Cl (h ++ [(y, c)]) := by
    intro h y c hc hcl
    rcases hc with hc | hc
    · exact hc (fun x hx => hcl x (List.mem_append_left _ hx))
    · exact hc (hcl (y, c) (by simp))
  have cl_nil : Cl [] := fun x hx => by simp at hx
  have hrv : G.toEnv.pay αm cstar + δ * (G.toEnv.surv αm cstar * Vs) = Vs := by
    rw [← hαmV]; exact rv_fix hS αm cstar
  -- values
  have hW : ∀ h, |W h| ≤ |Wr| + |Vs| + |V0| := by
    intro h; simp only [W]; split_ifs
    · linarith [abs_nonneg Vs, abs_nonneg V0]
    · linarith [abs_nonneg Wr, abs_nonneg V0]
    · linarith [abs_nonneg Wr, abs_nonneg Vs]
  have heq : ∀ h, W h = ∑' c, (σ.long h c).toReal * (G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)])) := by
    intro h
    by_cases h0 : h = []
    · subst h0
      simp only [σ, ↓reduceIte]
      rw [w_pure]
      have : ∀ y, W ([] ++ [(y, G.toEnv.zero)]) = V0 := fun y => by
        simp only [W, if_neg (snoc_ne [] _), if_neg (ncl_snoc [] y _ (Or.inr (Ne.symm hz)))]
      simp only [this, one_mul, sum_const_W hS, W, ↓reduceIte]
      rfl
    · by_cases hc : Cl h
      · simp only [σ, if_neg h0, if_pos hc]
        rw [w_pure]
        have : ∀ y, W (h ++ [(y, cstar)]) = Vs := fun y => by
          simp only [W, if_neg (snoc_ne h _), if_pos (cl_snoc h y hc)]
        simp only [this, one_mul, sum_const_W hS, W, if_neg h0, if_pos hc]
        exact hrv.symm
      · simp only [σ, if_neg h0, if_neg hc]
        rw [w_pure]
        have : ∀ y, W (h ++ [(y, G.toEnv.zero)]) = V0 := fun y => by
          simp only [W, if_neg (snoc_ne h _), if_neg (ncl_snoc h y _ (Or.inl hc))]
        simp only [this, one_mul, sum_const_W hS, W, if_neg h0, if_neg hc]
        exact (rv_fix hS α0 G.toEnv.zero).symm
  have hone : ∀ h c, G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)]) ≤ W h := by
    intro h c
    by_cases h0 : h = []
    · subst h0
      by_cases hcc : c = cstar
      · subst hcc
        have : ∀ y, W ([] ++ [(y, c)]) = Vs := fun y => by
          simp only [W, if_neg (snoc_ne [] _), if_pos (cl_snoc [] y cl_nil)]
        simp only [σ, ↓reduceIte, this, one_mul, sum_const_W hS, W]
        exact hIC0
      · have : ∀ y, W ([] ++ [(y, c)]) = V0 := fun y => by
          simp only [W, if_neg (snoc_ne [] _), if_neg (ncl_snoc [] y c (Or.inr hcc))]
        simp only [σ, ↓reduceIte, this, one_mul, sum_const_W hS, W]
        have := A1_int hS hA1 αr c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
        show _ ≤ G.toEnv.pay αr G.toEnv.zero + δ * (G.toEnv.surv αr G.toEnv.zero * V0)
        linarith
    · by_cases hc : Cl h
      · simp only [σ, if_neg h0, if_pos hc, W]
        by_cases hcc : c = cstar
        · subst hcc
          simp only [if_neg (snoc_ne h _), if_pos (cl_snoc h _ hc), one_mul, sum_const_W hS]
          exact hrv.le
        · simp only [if_neg (snoc_ne h _), if_neg (ncl_snoc h _ c (Or.inr hcc)), one_mul,
            sum_const_W hS]
          have h1 := A1_int hS hA1 αm c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
          have h2 := hhold αm hαm
          linarith
      · simp only [σ, if_neg h0, if_neg hc, W]
        simp only [if_neg (snoc_ne h _), if_neg (ncl_snoc h _ c (Or.inl hc)), one_mul,
          sum_const_W hS]
        have := A1_int hS hA1 α0 c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
        have e := rv_fix (δ := δ) hS α0 G.toEnv.zero
        linarith
  obtain ⟨hval, hseq⟩ := verify_seq ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ W (|Wr| + |Vs| + |V0|)
    (by positivity) hW heq hone
  -- the equilibrium
  have hroot_zero : ∀ h : G.toEnv.History, h ≠ [] → (∀ x ∈ h, x.2 = cstar) →
      G.toEnv.actionLik σ.long h = 0 := by
    intro h h0 hall
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h0
    refine lik_zero _ _ ⟨0, by simp⟩ ?_
    have hx : x.2 = cstar := hall x (by simp)
    simp only [σ, List.take_zero, ↓reduceIte, List.get_eq_getElem, List.getElem_cons_zero, hx,
      PMF.pure_apply, if_neg hz]
  have hSE : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ := by
    refine ⟨fun h => ?_, hseq, fun h => ?_, fun h hu' => ?_, ?_⟩
    · simp only [μ]; split_ifs
      · exact ⟨hp.1.le, hp.2.le⟩
      · exact ⟨le_refl 0, zero_le_one⟩
      · exact ⟨zero_le_one, le_refl 1⟩
    · by_cases h0 : h = []
      · subst h0
        simp only [σ, μ, ↓reduceIte]
        rw [mixBelief_pure_zero p hp G.toEnv.zero cstar hz]
        exact hαr
      · by_cases hc : Cl h
        · simp only [σ, μ, if_neg h0, if_pos hc, mixBelief_pure_self]
          exact hαm
        · simp only [σ, μ, if_neg h0, if_neg hc, mixBelief_one]
          exact hα0
    · by_cases h0 : h = []
      · subst h0
        simp only [μ, ↓reduceIte]
        unfold Env.bayes Env.uncondProb Env.histProb
        simp
      · by_cases hall : ∀ x ∈ h, x.2 = cstar
        · simp only [μ, if_neg h0]
          rw [if_pos hall]
          obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h0
          have hx : x.2 = cstar := hall x (by simp)
          have hR : G.toEnv.histProb σ.long σ.short (x :: t) = 0 := by
            refine hist_zero _ _ _ ⟨0, by simp⟩ ?_
            simp only [σ, List.take_zero, ↓reduceIte, List.get_eq_getElem,
              List.getElem_cons_zero, hx, PMF.pure_apply, if_neg hz]
          unfold Env.bayes
          rw [hR, mul_zero, zero_div]
        · simp only [μ, if_neg h0]
          rw [if_neg hall]
          push Not at hall
          obtain ⟨x, hx, hne⟩ := hall
          exact (bayes_one p σ cstar h x hx hne hu').symm
    · refine ⟨fun k h => trem (ew k) (σ.long h) ν, fun k h c => trem_pos _ ν hν k c,
        fun h c => trem_tendsto _ ν c, fun h => ?_⟩
      by_cases h0 : h = []
      · subst h0
        simp only [μ, ↓reduceIte]
        refine tendsto_const_nhds.congr (fun k => ?_)
        unfold Env.actionPosterior Env.actionLik
        simp
      · by_cases hall : ∀ x ∈ h, x.2 = cstar
        · simp only [μ, if_neg h0]
          rw [if_pos hall]
          have hL := lik_tendsto' (fun k h => trem (ew k) (σ.long h) ν) σ.long
            (fun h c => trem_tendsto _ ν c) h
          rw [hroot_zero h h0 hall] at hL
          unfold Env.actionPosterior
          simp only [lik_committed_one cstar h hall, mul_one]
          have hlim : Tendsto (fun k => p * G.toEnv.actionLik (fun h => trem (ew k) (σ.long h) ν) h /
              (p * G.toEnv.actionLik (fun h => trem (ew k) (σ.long h) ν) h + (1 - p))) atTop
              (𝓝 (p * 0 / (p * 0 + (1 - p)))) :=
            (hL.const_mul p).div ((hL.const_mul p).add_const (1 - p))
              (by rw [mul_zero, zero_add]; linarith [hp.2] : p * 0 + (1 - p) ≠ 0)
          rwa [show p * 0 / (p * 0 + (1 - p)) = 0 by simp] at hlim
        · simp only [μ, if_neg h0]
          rw [if_neg hall]
          push Not at hall
          obtain ⟨x, hx, hne⟩ := hall
          refine tendsto_const_nhds.congr (fun k => ?_)
          exact (post_one p hp.1 _ (fun g c => trem_pos _ ν hν k c) cstar h x hx hne).symm
  have hMk : ∀ h h', μ h = μ h' → σ.long h = σ.long h' ∧ σ.short h = σ.short h' := by
    have hp0 : p ≠ 0 := hp.1.ne'
    have hp1 : p ≠ 1 := hp.2.ne
    intro h h' he
    by_cases h0 : h = [] <;> by_cases h0' : h' = [] <;> by_cases hc : Cl h <;>
      by_cases hc' : Cl h' <;>
      simp only [μ, σ, h0, h0', hc, hc', ↓reduceIte, if_false, if_true] at he ⊢ <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact ⟨trivial, trivial⟩
        | exact absurd he hp0
        | exact absurd he hp1
        | exact absurd he.symm hp0
        | exact absurd he.symm hp1
        | exact absurd he zero_ne_one
        | exact absurd he one_ne_zero
        | skip
  have hpay : G.toEnv.eqPayoff δ σ = Wr := by
    unfold Env.eqPayoff
    rw [hval []]
    simp only [W, ↓reduceIte]
  exact ⟨σ, μ, ⟨hSE, hMk⟩, hpay⟩

/-- **Theorem 1, converse, first case** (IC fails strictly at `β = 0` but holds at `β = 1`),
under the gap `\bar V_0 < V_*`. -/
theorem converse_case1_explicit [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hfail0 : ∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ) <
        G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ))
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) ≤
        G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hgap : G.toEnv.upperStatic δ < G.toEnv.lowerStackelberg δ) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs cstar δ p).Nonempty ∧
      G.toEnv.lowerMarkov cstar δ p ≤ G.toEnv.lowerStackelberg δ -
        (G.toEnv.lowerStackelberg δ - G.toEnv.upperStatic δ) / 2 := by
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  set Vs := G.toEnv.lowerStackelberg δ
  set Vb := G.toEnv.upperStatic δ
  have hz : cstar ≠ G.toEnv.zero := by
    intro hz
    obtain ⟨r, hr⟩ := NE.nash_nonempty hu hB (PMF.pure G.toEnv.zero)
    have h1 := hfail0 r hr
    rw [hz] at h1
    have hs := mul_pos (dpos (δ := δ)) (surv_pos hS r G.toEnv.zero)
    nlinarith
  obtain ⟨α0, hα0, hα0V⟩ := exists_max (δ := δ) hG hS hz
  -- the IC failure persists near `β = 0`
  obtain ⟨η1, hη1, hn1⟩ := near_zero hS hz
    (fun r => G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * Vs) -
      (G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * Vb)))
    (((pay_cont hS cstar).add (continuous_const.mul ((surv_cont hS cstar).mul continuous_const))).sub
      ((pay_cont hS _).add (continuous_const.mul ((surv_cont hS _).mul continuous_const)))) 0
    (fun r hr => by have := hfail0 r hr; linarith)
  -- the separating payoff stays below the midpoint near `β = 0`
  obtain ⟨η2, hη2, hn2⟩ := near_zero hS hz
    (fun r => G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * Vb))
    ((pay_cont hS _).add (continuous_const.mul ((surv_cont hS _).mul continuous_const)))
    ((Vb + Vs) / 2)
    (fun r hr => by
      have h1 := upperStatic_ge (δ := δ) hS r hr
      have h2 := rv_fix (δ := δ) hS r G.toEnv.zero
      have hs := dsurv_lt_one (δ := δ) hS r G.toEnv.zero
      have hs0 := dsurv_nonneg (δ := δ) hS r G.toEnv.zero
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.le)
      nlinarith)
  have hlow : max (1 - min η1 η2) 0 < 1 := max_lt (by linarith [lt_min hη1 hη2]) one_pos
  filter_upwards [Ioo_mem_nhdsLT hlow] with p hp
  have hp0 : 0 < p := lt_of_le_of_lt (le_max_right _ _) hp.1
  have hp1 : 1 - min η1 η2 < p := lt_of_le_of_lt (le_max_left _ _) hp.1
  have hpI : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp.2⟩
  have hβ : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith⟩
  obtain ⟨αr, hαr⟩ := NE.nash_nonempty hu hB (G.toEnv.binary (1 - p) cstar)
  have hb1 := hn1 (1 - p) hβ (by linarith [min_le_left η1 η2]) αr hαr
  have hb2 := hn2 (1 - p) hβ (by linarith [min_le_right η1 η2]) αr hαr
  obtain ⟨σ, μ, hm, hpay⟩ := separating hG hA1 cstar hcstar hz p hpI αr hαr α0 hα0
    (fun r hr => by rw [hα0V]; exact hhold1 r hr) (by rw [hα0V]; linarith)
  have hmem : G.toEnv.eqPayoff δ σ ∈ G.toEnv.markovPayoffs cstar δ p := ⟨σ, μ, hm, rfl⟩
  have hbdd : BddBelow (G.toEnv.markovPayoffs cstar δ p) := by
    refine ⟨0, ?_⟩
    rintro x ⟨σ', μ', -, rfl⟩
    exact cont_nonneg G.toEnv ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) (pay_nonneg hS) _ _ _
  refine ⟨⟨_, hmem⟩, (csInf_le hbdd hmem).trans ?_⟩
  rw [hpay, hα0V]
  linarith

theorem converse_case1_main [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hfail0 : ∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ) <
        G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ))
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) ≤
        G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hgap : G.toEnv.upperStatic δ < G.toEnv.lowerStackelberg δ) :
    ∃ ε > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs cstar δ p).Nonempty ∧
      G.toEnv.lowerMarkov cstar δ p ≤ G.toEnv.lowerStackelberg δ - ε :=
  ⟨_, by linarith, converse_case1_explicit hG hA1 cstar hcstar hfail0 hhold1 hgap⟩

end

end ReputationExit.CVδ



namespace ReputationExit.CVδ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.L3 ReputationExit.SEδ ReputationExit.P3δ

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

lemma binary_one' {cs : G.toEnv.C} (hz : cs ≠ G.toEnv.zero) :
    G.toEnv.binary 1 cs = PMF.pure cs := mixTwo_one _ _ hz

/-- The binding point of the incentive constraint (proof of Theorem 1, converse, second case):
if `g > 0` on `N(c*)`, `g ≤ 0` somewhere on `N(β₀ c*)` with `β₀ ∈ (0,1)`, and every `N(β c*)` is
connected, then `g` vanishes at some profile of `N(β̂ c*)` with `β̂ ∈ (0,1)`. -/
lemma binding_point (h : SA G ξ Bv) {cs : G.toEnv.C} (hz : cs ≠ G.toEnv.zero)
    [∀ i, Nonempty (A i)] (hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2)
    (hB : ∃ B, ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B)
    (hconn : ∀ β ∈ Set.Icc (0 : ℝ) 1, IsPreconnected (G.toEnv.resp (G.toEnv.binary β cs)))
    (g : MixedProfile A → ℝ) (hg : Continuous g)
    (h1 : ∀ r ∈ G.toEnv.resp (PMF.pure cs), 0 < g r)
    (β0 : ℝ) (hβ0 : β0 ∈ Set.Ioo (0 : ℝ) 1) (r0 : MixedProfile A)
    (hr0 : r0 ∈ G.toEnv.resp (G.toEnv.binary β0 cs)) (hg0 : g r0 ≤ 0) :
    ∃ βh ∈ Set.Ioo (0 : ℝ) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary βh cs), g a = 0 := by
  set K := Sset G cs ∩ {z | g z.2 ≤ 0}
  have hK : IsCompact K :=
    (Sset_compact h hz).inter_right (isClosed_le (hg.comp continuous_snd) continuous_const)
  have hKne : K.Nonempty := ⟨(β0, r0), ⟨⟨⟨hβ0.1.le, hβ0.2.le⟩, hr0⟩, hg0⟩⟩
  obtain ⟨z1, hz1, hmax⟩ := hK.exists_isMaxOn hKne continuous_fst.continuousOn
  set βh := z1.1
  have hβ0le : β0 ≤ βh := hmax (show (β0, r0) ∈ K from ⟨⟨⟨hβ0.1.le, hβ0.2.le⟩, hr0⟩, hg0⟩)
  have hβh1 : βh < 1 := by
    rcases lt_or_eq_of_le hz1.1.1.2 with hl | he
    · exact hl
    · exfalso
      have hr := hz1.1.2
      rw [show z1.1 = 1 from he, binary_one' hz] at hr
      have := h1 _ hr
      have := hz1.2
      simp only [Set.mem_ofPred_eq] at this
      linarith
  have hβI : βh ∈ Set.Icc (0 : ℝ) 1 := hz1.1.1
  -- a profile with `g ≥ 0` at `βh`, as a limit from the right
  let βs : ℕ → ℝ := fun k => βh + (1 - βh) / ((k : ℝ) + 2)
  have hβs_gt : ∀ k, βh < βs k := fun k => by
    have : 0 < (1 - βh) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    simp only [βs]; linarith
  have hβs_le : ∀ k, βs k ≤ 1 := fun k => by
    have : (1 - βh) / ((k : ℝ) + 2) ≤ 1 - βh := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [βs]; linarith
  have hβs_lim : Tendsto βs atTop (𝓝 βh) := by
    have : Tendsto (fun k : ℕ => (1 - βh) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [βs] using (tendsto_const_nhds (x := βh)).add this
  have hex : ∀ k, ∃ r, r ∈ G.toEnv.resp (G.toEnv.binary (βs k) cs) :=
    fun k => NE.nash_nonempty hu hB _
  choose rs hrs using hex
  have hmemS : ∀ k, (βs k, rs k) ∈ Sset G cs :=
    fun k => ⟨⟨(le_of_lt (lt_of_le_of_lt hβI.1 (hβs_gt k))), hβs_le k⟩, hrs k⟩
  have hgpos : ∀ k, 0 < g (rs k) := by
    intro k
    by_contra hc; push Not at hc
    have := hmax (show (βs k, rs k) ∈ K from ⟨hmemS k, hc⟩)
    simp only [Set.mem_ofPred_eq] at this
    linarith [hβs_gt k]
  obtain ⟨z2, hz2, φ, hφ, hlim⟩ := (Sset_compact h hz).tendsto_subseq hmemS
  have hz2β : z2.1 = βh := by
    have h1' : Tendsto (fun k => (βs (φ k), rs (φ k)).1) atTop (𝓝 z2.1) :=
      (continuous_fst.tendsto _).comp hlim
    exact tendsto_nhds_unique h1' (hβs_lim.comp hφ.tendsto_atTop)
  have hgz2 : 0 ≤ g z2.2 := by
    have h2' : Tendsto (fun k => g (βs (φ k), rs (φ k)).2) atTop (𝓝 (g z2.2)) :=
      ((hg.comp continuous_snd).tendsto _).comp hlim
    exact ge_of_tendsto h2' (Eventually.of_forall (fun k => (hgpos (φ k)).le))
  have hr2 : z2.2 ∈ G.toEnv.resp (G.toEnv.binary βh cs) := by
    have := hz2.2; rwa [hz2β] at this
  -- intermediate values on the connected set `N(βh c*)`
  have hsub := (hconn βh hβI).intermediate_value hz1.1.2 hr2 hg.continuousOn
  have hg1 : g z1.2 ≤ 0 := hz1.2
  obtain ⟨a, ha, hga⟩ := hsub ⟨hg1, hgz2⟩
  exact ⟨βh, ⟨lt_of_lt_of_le hβ0.1 hβ0le, hβh1⟩, a, ha, hga⟩

/-! ## The mixing equilibrium -/

lemma mixTwo_toReal {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d)
    (x : C) : (mixTwo β c d x).toReal =
      (if x = c then β else 0) + (if x = d then 1 - β else 0) := by
  rw [mixTwo_apply, clip_of' h0 h1]
  by_cases hx : x = c
  · subst hx
    simp [hcd, ENNReal.toReal_ofReal h0]
  · by_cases hxd : x = d
    · subst hxd
      simp [hx, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - β)]
    · simp [hx, hxd]

lemma mixTwo_tsum {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d)
    (g : C → ℝ) : ∑' x, (mixTwo β c d x).toReal * g x = β * g c + (1 - β) * g d := by
  classical
  rw [tsum_eq_sum (s := {c, d}) (fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [mixTwo_toReal β h0 h1 c d hcd, if_neg hx.1, if_neg hx.2]; ring)]
  rw [Finset.sum_pair hcd, mixTwo_toReal β h0 h1 c d hcd, mixTwo_toReal β h0 h1 c d hcd]
  simp [hcd, Ne.symm hcd]

lemma mixBelief_mixTwo {C : Set ℝ} (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (c z : C) (hcz : c ≠ z) :
    mixBelief p (mixTwo s c z) c = mixTwo (p * s + (1 - p)) c z := by
  have hb0 : 0 ≤ p * s + (1 - p) := by nlinarith
  have hb1 : p * s + (1 - p) ≤ 1 := by nlinarith
  ext x
  rw [mixBelief_apply', clip_of' hp0 hp1, mixTwo_apply, mixTwo_apply, clip_of' hs0 hs1,
    clip_of' hb0 hb1]
  by_cases hx : x = c
  · subst hx
    simp only [if_pos rfl, if_neg hcz, add_zero, PMF.pure_apply, mul_one, ite_true]
    rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (mul_nonneg hp0 hs0) (by linarith)]
  · by_cases hxz : x = z
    · subst hxz
      simp only [if_neg hx, if_pos rfl, zero_add, PMF.pure_apply, mul_zero, add_zero, ite_true]
      rw [← ENNReal.ofReal_mul hp0]
      congr 1; ring
    · simp [hx, hxz]

variable (E' : Env (MixedProfile A) Y)

lemma hist_eq_lik (τ : G.toEnv.History → PMF G.toEnv.C) (σS : G.toEnv.History → MixedProfile A)
    (h : G.toEnv.History) :
    G.toEnv.histProb τ σS h = G.toEnv.actionLik τ h *
      ∏ s : Fin h.length, G.toEnv.sig (σS (h.take s)) (h.get s).2 (h.get s).1 := by
  unfold Env.histProb Env.stepProb Env.actionLik
  rw [← Finset.prod_mul_distrib]

open Classical in
/-- **Mixing Markov equilibrium** (proof of Theorem 1, converse, second case). -/
theorem mixing [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcs : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hz : cstar ≠ G.toEnv.zero) (βh : ℝ) (hβ : βh ∈ Set.Ioo (0 : ℝ) 1)
    (a : MixedProfile A) (ha : a ∈ G.toEnv.resp (G.toEnv.binary βh cstar))
    (α0 : MixedProfile A) (hα0 : α0 ∈ G.toEnv.resp (PMF.pure G.toEnv.zero))
    (hhold : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero) ≤
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hind : G.toEnv.pay a cstar + δ * (G.toEnv.surv a cstar * G.toEnv.lowerStackelberg δ) =
      G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero))
    (p : ℝ) (hp : p ∈ Set.Ioo (1 - βh) 1) :
    ∃ σ μ, G.toEnv.IsMarkovPerfect cstar δ p σ μ ∧
      G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero *
        G.toEnv.repeatedValue δ α0 G.toEnv.zero) := by
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  obtain ⟨αm, hαm, hαmV⟩ := exists_min hS hz hcs (NE.nash_nonempty hu hB (PMF.pure cstar))
  obtain ⟨ν, hν⟩ := exists_full hG.1.1 G.zero_mem
  have hp0 : 0 < p := by linarith [hβ.2, hp.1]
  have hp1 : p < 1 := hp.2
  set s := (βh - (1 - p)) / p with hs_def
  have hs0 : 0 < s := div_pos (by linarith [hp.1]) hp0
  have hs1 : s < 1 := by rw [div_lt_one hp0]; linarith [hβ.2]
  have hps : p * s = βh - (1 - p) := by rw [hs_def]; field_simp
  set μ1 := p * s / (p * s + (1 - p))
  have hden : 0 < p * s + (1 - p) := by nlinarith
  have hμ10 : 0 < μ1 := div_pos (mul_pos hp0 hs0) hden
  have hμ1p : μ1 < p := by
    have := mul_pos (mul_pos hp0 (sub_pos.2 hp1)) (sub_pos.2 hs1)
    rw [div_lt_iff₀ hden]; nlinarith
  set Vs := G.toEnv.lowerStackelberg δ
  set V0 := G.toEnv.repeatedValue δ α0 G.toEnv.zero
  set Wa := G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * V0)
  have hV00 : 0 ≤ V0 := rv_nonneg hS _ _
  let Cl : G.toEnv.History → Prop := fun h => ∀ x ∈ h, x.2 = cstar
  let σ : G.toEnv.Strategy :=
    ⟨fun h => if h = [] then mixTwo s cstar G.toEnv.zero else
      if Cl h then PMF.pure cstar else PMF.pure G.toEnv.zero,
     fun h => if h = [] then a else if Cl h then αm else α0⟩
  let μ : G.toEnv.History → ℝ := fun h => if h = [] then p else if Cl h then μ1 else 1
  let W : G.toEnv.History → ℝ := fun h => if h = [] then Wa else if Cl h then Vs else V0
  have snoc_ne : ∀ h (x : Y × G.toEnv.C), h ++ [x] ≠ [] := fun h x => by simp
  have cl_snoc : ∀ h y, Cl h → Cl (h ++ [(y, cstar)]) := by
    intro h y hc x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hc x hx
    · simp at hx; rw [hx]
  have ncl_snoc : ∀ h y c, (¬ Cl h ∨ c ≠ cstar) → ¬ Cl (h ++ [(y, c)]) := by
    intro h y c hc hcl
    rcases hc with hc | hc
    · exact hc (fun x hx => hcl x (List.mem_append_left _ hx))
    · exact hc (hcl (y, c) (by simp))
  have cl_nil : Cl [] := fun x hx => by simp at hx
  have hrv : G.toEnv.pay αm cstar + δ * (G.toEnv.surv αm cstar * Vs) = Vs := by
    rw [← hαmV]; exact rv_fix hS αm cstar
  -- values
  have hW : ∀ h, |W h| ≤ |Wa| + |Vs| + |V0| := by
    intro h; simp only [W]; split_ifs
    · linarith [abs_nonneg Vs, abs_nonneg V0]
    · linarith [abs_nonneg Wa, abs_nonneg V0]
    · linarith [abs_nonneg Wa, abs_nonneg Vs]
  have Wc : ∀ y, W ([] ++ [(y, cstar)]) = Vs := fun y => by
    simp only [W, if_neg (snoc_ne [] _), if_pos (cl_snoc [] y cl_nil)]
  have Wo : ∀ y c, c ≠ cstar → W ([] ++ [(y, c)]) = V0 := fun y c hc => by
    simp only [W, if_neg (snoc_ne [] _), if_neg (ncl_snoc [] y c (Or.inr hc))]
  have heq : ∀ h, W h = ∑' c, (σ.long h c).toReal * (G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)])) := by
    intro h
    by_cases h0 : h = []
    · subst h0
      simp only [σ, ↓reduceIte]
      rw [mixTwo_tsum s hs0.le hs1.le cstar G.toEnv.zero hz]
      simp only [Wc, Wo _ _ (Ne.symm hz), one_mul, sum_const_W hS]
      simp only [W, ↓reduceIte]
      rw [hind]; ring
    · by_cases hc : Cl h
      · simp only [σ, if_neg h0, if_pos hc]
        rw [w_pure]
        have : ∀ y, W (h ++ [(y, cstar)]) = Vs := fun y => by
          simp only [W, if_neg (snoc_ne h _), if_pos (cl_snoc h y hc)]
        simp only [this, one_mul, sum_const_W hS, W, if_neg h0, if_pos hc]
        exact hrv.symm
      · simp only [σ, if_neg h0, if_neg hc]
        rw [w_pure]
        have : ∀ y, W (h ++ [(y, G.toEnv.zero)]) = V0 := fun y => by
          simp only [W, if_neg (snoc_ne h _), if_neg (ncl_snoc h y _ (Or.inl hc))]
        simp only [this, one_mul, sum_const_W hS, W, if_neg h0, if_neg hc]
        exact (rv_fix hS α0 G.toEnv.zero).symm
  have hone : ∀ h c, G.toEnv.pay (σ.short h) c +
      δ * ∑ y, G.toEnv.survSig (σ.short h) c y * W (h ++ [(y, c)]) ≤ W h := by
    intro h c
    by_cases h0 : h = []
    · subst h0
      by_cases hcc : c = cstar
      · subst hcc
        simp only [σ, ↓reduceIte, Wc, one_mul, sum_const_W hS, W]
        exact hind.le
      · simp only [σ, ↓reduceIte, Wo _ _ hcc, one_mul, sum_const_W hS, W]
        have := A1_int hS hA1 a c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
        show _ ≤ G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * V0)
        linarith
    · by_cases hc : Cl h
      · simp only [σ, if_neg h0, if_pos hc, W]
        by_cases hcc : c = cstar
        · subst hcc
          simp only [if_neg (snoc_ne h _), if_pos (cl_snoc h _ hc), one_mul, sum_const_W hS]
          exact hrv.le
        · simp only [if_neg (snoc_ne h _), if_neg (ncl_snoc h _ c (Or.inr hcc)), one_mul,
            sum_const_W hS]
          have h1 := A1_int hS hA1 αm c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
          have h2 := hhold αm hαm
          linarith
      · simp only [σ, if_neg h0, if_neg hc, W]
        simp only [if_neg (snoc_ne h _), if_neg (ncl_snoc h _ c (Or.inl hc)), one_mul,
          sum_const_W hS]
        have := A1_int hS hA1 α0 c (δ * V0) (mul_nonneg (dpos (δ := δ)).le hV00)
        have e := rv_fix (δ := δ) hS α0 G.toEnv.zero
        linarith
  obtain ⟨hval, hseq⟩ := verify_seq ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ W (|Wa| + |Vs| + |V0|)
    (by positivity) hW heq hone
  -- the rational likelihood of a clean nonempty history is `s`
  have hlik : ∀ h : G.toEnv.History, h ≠ [] → Cl h → G.toEnv.actionLik σ.long h = s := by
    intro h h0 hall
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h0
    unfold Env.actionLik
    erw [Fin.prod_univ_succ]
    have hx : x.2 = cstar := hall x (by simp)
    have e0 : ((σ.long ((x :: t).take ((0 : Fin (x :: t).length) : ℕ)))
        ((x :: t).get 0).2).toReal = s := by
      simp only [σ, Fin.val_zero, List.take_zero, ↓reduceIte, List.get_eq_getElem,
        List.getElem_cons_zero, hx]
      rw [mixTwo_toReal s hs0.le hs1.le cstar G.toEnv.zero hz, if_pos rfl, if_neg hz]; ring
    rw [e0]
    have e1 : ∀ i : Fin t.length,
        ((σ.long ((x :: t).take ((Fin.succ i : Fin (x :: t).length) : ℕ)))
          ((x :: t).get (Fin.succ i)).2).toReal = 1 := by
      intro i
      have hne : (x :: t).take ((Fin.succ i : Fin (x :: t).length) : ℕ) ≠ [] := by simp
      have hcl : Cl ((x :: t).take ((Fin.succ i : Fin (x :: t).length) : ℕ)) :=
        fun y hy => hall y (List.mem_of_mem_take hy)
      have hy : ((x :: t).get (Fin.succ i)).2 = cstar := hall _ (List.get_mem _ _)
      simp only [σ, if_neg hne, if_pos hcl, hy, PMF.pure_apply, if_true, ENNReal.toReal_one]
    rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_const_one, mul_one]
  have hSE : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ := by
    refine ⟨fun h => ?_, hseq, fun h => ?_, fun h hu' => ?_, ?_⟩
    · simp only [μ]; split_ifs
      · exact ⟨hp0.le, hp1.le⟩
      · exact ⟨hμ10.le, by linarith⟩
      · exact ⟨zero_le_one, le_refl 1⟩
    · by_cases h0 : h = []
      · subst h0
        simp only [σ, μ, ↓reduceIte]
        rw [mixBelief_mixTwo p s hp0.le hp1.le hs0.le hs1.le cstar G.toEnv.zero hz,
          show p * s + (1 - p) = βh by linarith]
        exact ha
      · by_cases hc : Cl h
        · simp only [σ, μ, if_neg h0, if_pos hc, mixBelief_pure_self]
          exact hαm
        · simp only [σ, μ, if_neg h0, if_neg hc, mixBelief_one]
          exact hα0
    · by_cases h0 : h = []
      · subst h0
        simp only [μ, ↓reduceIte]
        unfold Env.bayes Env.uncondProb Env.histProb
        simp
      · by_cases hall : ∀ x ∈ h, x.2 = cstar
        · simp only [μ, if_neg h0]
          rw [if_pos hall]
          unfold Env.bayes
          unfold Env.uncondProb at hu' ⊢
          rw [hist_eq_lik, hist_eq_lik (τ := Env.committed cstar), hlik h h0 hall,
            lik_committed_one cstar h hall] at hu' ⊢
          set S := ∏ s : Fin h.length, G.toEnv.sig (σ.short (h.take s)) (h.get s).2 (h.get s).1
          have hS0 : S ≠ 0 := by
            intro h0'; rw [h0'] at hu'; simp at hu'
          simp only [μ1]
          field_simp
        · simp only [μ, if_neg h0]
          rw [if_neg hall]
          push Not at hall
          obtain ⟨x, hx, hne⟩ := hall
          exact (bayes_one p σ cstar h x hx hne hu').symm
    · refine ⟨fun k h => trem (ew k) (σ.long h) ν, fun k h c => trem_pos _ ν hν k c,
        fun h c => trem_tendsto _ ν c, fun h => ?_⟩
      by_cases h0 : h = []
      · subst h0
        simp only [μ, ↓reduceIte]
        refine tendsto_const_nhds.congr (fun k => ?_)
        unfold Env.actionPosterior Env.actionLik
        simp
      · by_cases hall : ∀ x ∈ h, x.2 = cstar
        · simp only [μ, if_neg h0]
          rw [if_pos hall]
          have hL := lik_tendsto' (fun k h => trem (ew k) (σ.long h) ν) σ.long
            (fun h c => trem_tendsto _ ν c) h
          rw [hlik h h0 hall] at hL
          unfold Env.actionPosterior
          simp only [lik_committed_one cstar h hall, mul_one]
          exact (hL.const_mul p).div ((hL.const_mul p).add_const (1 - p)) hden.ne'
        · simp only [μ, if_neg h0]
          rw [if_neg hall]
          push Not at hall
          obtain ⟨x, hx, hne⟩ := hall
          refine tendsto_const_nhds.congr (fun k => ?_)
          exact (post_one p hp0 _ (fun g c => trem_pos _ ν hν k c) cstar h x hx hne).symm
  have hMk : ∀ h h', μ h = μ h' → σ.long h = σ.long h' ∧ σ.short h = σ.short h' := by
    have e1 : p ≠ μ1 := hμ1p.ne'
    have e2 : p ≠ 1 := hp1.ne
    have e3 : μ1 ≠ 1 := (hμ1p.trans hp1).ne
    intro h h' he
    by_cases h0 : h = [] <;> by_cases h0' : h' = [] <;> by_cases hc : Cl h <;>
      by_cases hc' : Cl h' <;>
      simp only [μ, σ, h0, h0', hc, hc', ↓reduceIte, if_false, if_true] at he ⊢ <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact ⟨trivial, trivial⟩
        | exact absurd he e1
        | exact absurd he e2
        | exact absurd he e3
        | exact absurd he.symm e1
        | exact absurd he.symm e2
        | exact absurd he.symm e3
        | skip
  have hpay : G.toEnv.eqPayoff δ σ = Wa := by
    unfold Env.eqPayoff
    rw [hval []]
    simp only [W, ↓reduceIte]
  exact ⟨σ, μ, ⟨hSE, hMk⟩, hpay⟩

/-- **Theorem 1, converse, second case** (the paper's construction): if IC holds strictly at
`β = 1` but fails at some interior `β`, and `N(β c*)` is connected, then there are `β̂ ∈ (0,1)` and
`a ∈ N(β̂ c*)` at which the long-run player is indifferent, and for every prior
`μ₀(ω_R) ∈ (1 - β̂, 1)` the mixing Markov equilibrium pays `f(a,0)[v(a,0) + \bar V_0]`. -/
theorem converse_mixing_main [∀ i, Nonempty (A i)] (hG : G.Standing) (hA1 : G.Assumption1)
    (cstar : G.toEnv.C) (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar)
    (hconn : G.ConnectedNash cstar)
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) <
        G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hfail : ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ) ≤
        G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ)) :
    ∃ βh ∈ Set.Ioo (0 : ℝ) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary βh cstar),
      G.toEnv.pay a cstar + δ * (G.toEnv.surv a cstar * G.toEnv.lowerStackelberg δ) =
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∧
      ∀ p ∈ Set.Ioo (1 - βh) 1,
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∈
          G.toEnv.markovPayoffs cstar δ p := by
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hu := hG.1.2.1
  have hB := hG.1.2.2.1
  obtain ⟨β0, hβ0, r0, hr0, hg0⟩ := hfail
  set Vs := G.toEnv.lowerStackelberg δ
  set Vb := G.toEnv.upperStatic δ
  have hz : cstar ≠ G.toEnv.zero := by
    intro hz
    have hr0' : r0 ∈ G.toEnv.resp (PMF.pure cstar) := by
      have := hr0; unfold Env.binary at this; rw [hz, binary_zero_zero] at this; rw [hz]
      exact this
    have := hhold1 r0 hr0'
    linarith
  obtain ⟨α0, hα0, hα0V⟩ := exists_max (δ := δ) hG hS hz
  obtain ⟨βh, hβh, a, ha, hga⟩ := binding_point hS hz hu hB hconn
    (fun r => G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * Vs) -
      (G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * Vb)))
    (((pay_cont hS cstar).add (continuous_const.mul ((surv_cont hS cstar).mul continuous_const))).sub
      ((pay_cont hS _).add (continuous_const.mul ((surv_cont hS _).mul continuous_const))))
    (fun r hr => by have := hhold1 r hr; linarith) β0 hβ0 r0 hr0
    (by linarith)
  have hind : G.toEnv.pay a cstar + δ * (G.toEnv.surv a cstar * Vs) =
      G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * Vb) := by linarith
  refine ⟨βh, hβh, a, ha, hind, fun p hp => ?_⟩
  obtain ⟨σ, μ, hm, hpay⟩ := mixing hG hA1 cstar hcstar hz βh hβh a ha α0 hα0
    (fun r hr => by rw [hα0V]; exact (hhold1 r hr).le) (by rw [hα0V]; exact hind) p hp
  rw [hα0V] at hpay
  exact ⟨σ, μ, hm, hpay.symm⟩

end

end ReputationExit.CVδ



namespace ReputationExit.C3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.SEδ ReputationExit.P3δ

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

/-- In a Markov perfect equilibrium where the rational type separates at the start (plays `0`
for sure), the short-run players face `(1-p) c*` and the payoff is
`f(a,0)[v(a,0) + δ w]` with `w` a static Nash payoff at `0`. -/
lemma separating_payoff (hS : SA G ξ Bv) (hA1 : G.Assumption1) {cstar : G.toEnv.C}
    (hz : cstar ≠ G.toEnv.zero) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {σ : G.toEnv.Strategy}
    {μ : G.toEnv.History → ℝ} (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ)
    (h0 : σ.long [] = PMF.pure G.toEnv.zero) :
    ∃ a ∈ G.toEnv.resp (G.toEnv.binary (1 - p) cstar),
      ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
        G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by
  have hμ0 : μ [] = p := by
    rw [mu_clean hp hm.1 (fun z hz => by simp at hz), lik_nil]; field_simp; ring
  refine ⟨σ.short [], ?_, ?_⟩
  · have := hm.1.2.2.1 []
    rw [hμ0, h0, ← CVδ.mixTwo_zero' cstar G.toEnv.zero hz,
      CVδ.mixBelief_mixTwo p 0 hp.1.le hp.2.le le_rfl zero_le_one cstar G.toEnv.zero hz] at this
    unfold Env.binary
    simpa using this
  have hseq := hm.1.2.1
  obtain ⟨y0⟩ : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have e := surv_eq_sum hS (σ.short []) cstar
    have h1 := surv_pos hS (σ.short []) cstar
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e
    linarith
  have hR0 : Rev G.toEnv cstar ([] ++ [(y0, G.toEnv.zero)]) := Rev_snoc [] y0 (Ne.symm hz)
  set w1 := Wg G.toEnv δ σ ([] ++ [(y0, G.toEnv.zero)])
  have hw1 : ∀ y, Wg G.toEnv δ σ ([] ++ [(y, G.toEnv.zero)]) = w1 :=
    fun y => W_rev_const hp.1 hm (Rev_snoc [] y (Ne.symm hz)) hR0
  refine ⟨w1, ⟨W_rev_ge hS hA1 hp.1 hm hR0, W_rev_le hS hA1 hp.1 hm hR0⟩, ?_⟩
  have hbell := bellman_gen ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ []
  rw [h0, w_pure] at hbell
  unfold Qg at hbell
  simp only [hw1] at hbell
  rw [sum_const_W hS] at hbell
  exact hbell

/-- `c* ≠ 0` follows from the failure of IC at `β = 1`. -/
lemma cstar_ne_zero_of_fail [∀ i, Nonempty (A i)] (hG : G.Standing) (hS : SA G ξ Bv)
    {cstar : G.toEnv.C}
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ)) :
    cstar ≠ G.toEnv.zero := by
  intro hz
  obtain ⟨r, hr⟩ := NE.nash_nonempty hG.1.2.1 hG.1.2.2.1 (PMF.pure G.toEnv.zero)
  have h1 := hfail r (hz ▸ hr)
  rw [hz] at h1
  have h2 : G.toEnv.lowerStatic δ ≤ G.toEnv.repeatedValue δ r G.toEnv.zero :=
    csInf_le (rv_bdd_below hS _ _) ⟨r, hr, rfl⟩
  have h3 := rv_fix (δ := δ) hS r G.toEnv.zero
  have h4 := mul_nonneg (dpos (δ := δ)).le (surv_pos hS r G.toEnv.zero).le
  nlinarith

/-- **Theorem 1, converse, third case, pure equilibria.** If IC fails at `β = 1`, every Markov
perfect equilibrium in which the rational type plays a pure action at the start separates there,
and pays `f(a,0)[v(a,0) + δ w]` for some `a ∈ N((1-μ₀(ω_R)) c*)` and some static Nash payoff
`w ∈ [\underline V_0, \bar V_0]`. -/
theorem pure_separating (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) (hpure : ∃ c, σ.long [] = PMF.pure c) :
    σ.long [] = PMF.pure G.toEnv.zero ∧
    ∃ a ∈ G.toEnv.resp (G.toEnv.binary (1 - p) cstar),
      ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
        G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by
  haveI : ∀ i, Nonempty (A i) := fun i => ProbabilityMeasure.nonempty (σ.short [] i)
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hz := cstar_ne_zero_of_fail hG hS hfail
  have hne := no_pooling hG hA1 cstar hfail p hp σ μ hm
  obtain ⟨c, hc⟩ := hpure
  have hc0 : c = G.toEnv.zero := by
    by_contra hcz
    apply hne
    rw [hc, PMF.pure_apply, if_neg (Ne.symm hcz)]
  subst hc0
  exact ⟨hc, separating_payoff hS hA1 hz hp hm hc⟩

end

end ReputationExit.C3δ



namespace ReputationExit.C3δ

open ReputationExit.ValueAux hiding Wg Qg Rev Rev_ext Rev_snoc Wg_abs bound_nonneg Qg_abs bellman_gen one_shot_gen pos_eq mu_rev strat_rev W_rev_const
open ReputationExit.L3δ
open MeasureTheory Filter Topology ReputationExit.ValueAuxδ ReputationExit.L3 ReputationExit.TopAux
  ReputationExit.SEδ ReputationExit.P3δ

noncomputable section

lemma two_point {C : Set ℝ} (τ : PMF C) (c z : C) (hcz : c ≠ z)
    (h : ∀ x, x ≠ c → x ≠ z → τ x = 0) : (τ c).toReal + (τ z).toReal = 1 := by
  have e := τ.tsum_coe
  rw [tsum_eq_sum (s := {c, z}) (fun b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h b hb.1 hb.2), Finset.sum_pair hcz] at e
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), e, ENNReal.toReal_one]

lemma mixBelief_two {C : Set ℝ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (τ : PMF C) (c z : C)
    (hcz : c ≠ z) (h : ∀ x, x ≠ c → x ≠ z → τ x = 0) :
    mixBelief p τ c = mixTwo (p * (τ c).toReal + (1 - p)) c z := by
  set s := (τ c).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have htp := two_point τ c z hcz h
  have hs1 : s ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := τ z)]
  have hb0 : 0 ≤ p * s + (1 - p) := by nlinarith
  have hb1 : p * s + (1 - p) ≤ 1 := by nlinarith
  have hc : τ c = ENNReal.ofReal s := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  have hzv : τ z = ENNReal.ofReal (1 - s) := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top τ z)]; congr 1; linarith
  ext x
  rw [mixBelief_apply', clip_of' hp0 hp1, mixTwo_apply, clip_of' hb0 hb1]
  by_cases hx : x = c
  · subst hx
    simp only [if_pos rfl, if_neg hcz, add_zero, PMF.pure_apply, mul_one, ite_true]
    rw [hc, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (mul_nonneg hp0 hs0) (by linarith)]
  · by_cases hxz : x = z
    · subst hxz
      simp only [if_neg hx, if_pos rfl, zero_add, PMF.pure_apply, mul_zero, add_zero, ite_true]
      rw [hzv, ← ENNReal.ofReal_mul hp0]
      congr 1; ring
    · simp [hx, hxz, h x hx hxz]

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ} {δ : ℝ} [Fact (δ ∈ Set.Ioc (0 : ℝ) 1)]

/-- **Theorem 1, converse, third case: all Markov payoffs.** If IC fails at `β = 1`, every
Markov perfect equilibrium pays `f(a,0)[v(a,0) + δ w]` for some `β ∈ [1-μ₀(ω_R), 1)`,
some `a ∈ N(β c*)` and some static Nash payoff `w ∈ [\underline V_0, \bar V_0]`: the rational
type separates with positive probability at the start and is indifferent to doing so. -/
theorem markov_payoff_form (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
        G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by
  haveI : ∀ i, Nonempty (A i) := fun i => ProbabilityMeasure.nonempty (σ.short [] i)
  obtain ⟨ξ, Bv, hS⟩ := sa_of G hG
  have hz := cstar_ne_zero_of_fail hG hS hfail
  have hne := no_pooling hG hA1 cstar hfail p hp σ μ hm
  have hsupp : ∀ x, x ≠ cstar → x ≠ G.toEnv.zero → σ.long [] x = 0 :=
    fun x h1 h2 => long_other hS hA1 hp.1 hm hz [] x h2 h1
  set s := (σ.long [] cstar).toReal
  have htp := two_point (σ.long []) cstar G.toEnv.zero hz hsupp
  have h0pos : 0 < (σ.long [] G.toEnv.zero).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hμ0 : μ [] = p := by
    rw [mu_clean hp hm.1 (fun z hz => by simp at hz), lik_nil]; field_simp; ring
  refine ⟨p * s + (1 - p), ⟨by nlinarith [hp.1], by nlinarith [hp.1]⟩, σ.short [], ?_, ?_⟩
  · have := hm.1.2.2.1 []
    rw [hμ0, mixBelief_two p hp.1.le hp.2.le _ cstar G.toEnv.zero hz hsupp] at this
    exact this
  have hseq := hm.1.2.1
  obtain ⟨y0⟩ : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have e := surv_eq_sum hS (σ.short []) cstar
    have h1 := surv_pos hS (σ.short []) cstar
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e
    linarith
  have hR0 : Rev G.toEnv cstar ([] ++ [(y0, G.toEnv.zero)]) := Rev_snoc [] y0 (Ne.symm hz)
  set w1 := Wg G.toEnv δ σ ([] ++ [(y0, G.toEnv.zero)])
  have hw1 : ∀ y, Wg G.toEnv δ σ ([] ++ [(y, G.toEnv.zero)]) = w1 :=
    fun y => W_rev_const hp.1 hm (Rev_snoc [] y (Ne.symm hz)) hR0
  refine ⟨w1, ⟨W_rev_ge hS hA1 hp.1 hm hR0, W_rev_le hS hA1 hp.1 hm hR0⟩, ?_⟩
  have he := pos_eq ((boundsD (δ := δ) hS)) ((hdqD (δ := δ) hS)) σ hseq [] G.toEnv.zero h0pos
  unfold Qg at he
  simp only [hw1] at he
  rw [sum_const_W hS] at he
  unfold Env.eqPayoff
  exact he.symm

end

end ReputationExit.C3δ



namespace ReputationExit.C3δ

open Filter Topology

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]

/-- **Theorem 3, converse, third case.** If IC fails at `β = 1` for discount factors arbitrarily
close to one, then for such discount factors no Markov perfect equilibrium pools on `c*(δ)` at the
start, and every Markov payoff has the separating form `f(a,0)[v(a,0) + δ w]`. -/
theorem theorem_3_converse_fail_one_main (G : StageGame n A Y) (hG : G.Standing)
    (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hfreq : ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ a ∈ G.toEnv.resp (PMF.pure (cs δ)),
      G.toEnv.repeatedValue δ a (cs δ) <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ)) :
    ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : G.toEnv.Strategy)
      (μ : G.toEnv.History → ℝ), G.toEnv.IsMarkovPerfect (cs δ) δ p σ μ →
        σ.long [] G.toEnv.zero ≠ 0 ∧
        ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary β (cs δ)),
          ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
            G.toEnv.eqPayoff δ σ =
              G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by
  refine (hfreq.and_eventually (Ioo_mem_nhdsLT zero_lt_one)).mono ?_
  rintro δ ⟨hfail, hδI⟩ p hp σ μ hm
  haveI : Fact (δ ∈ Set.Ioc (0 : ℝ) 1) := ⟨⟨hδI.1, hδI.2.le⟩⟩
  exact ⟨no_pooling hG hA1 (cs δ) hfail p hp σ μ hm,
    markov_payoff_form hG hA1 (cs δ) hfail p hp σ μ hm⟩

end ReputationExit.C3δ


open Filter Topology ReputationExit in
theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing)
    (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hfreq : ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ a ∈ G.toEnv.resp (PMF.pure (cs δ)),
      G.toEnv.repeatedValue δ a (cs δ) <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ)) :
    ∃ᶠ δ in 𝓝[<] (1 : ℝ), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : G.toEnv.Strategy)
      (μ : G.toEnv.History → ℝ), G.toEnv.IsMarkovPerfect (cs δ) δ p σ μ →
        σ.long [] G.toEnv.zero ≠ 0 ∧
        ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary β (cs δ)),
          ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
            G.toEnv.eqPayoff δ σ =
              G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) :=
  ReputationExit.C3δ.theorem_3_converse_fail_one_main G hG hA1 cs hfreq
