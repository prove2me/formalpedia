-- Prove2me | solution 1 for ReputationExit.chain_store_markov_deterrence_behavior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:08:50.007005+00:00
-- url     : https://prove2.me/submissions/5b316b96-a00e-4d10-ab9c-27f4644a4fce

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Theorems.hex_bb.hex_be.Thm_ReputationExit_theorem_1_forward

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

end ReputationExit.ValueAux

namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore

noncomputable section

abbrev EA := EntrantAction
abbrev A : Fin 1 → Type := fun _ => EA

instance : MeasurableSingletonClass EA := ⟨fun _ => trivial⟩

lemma univ_EA : (Finset.univ : Finset EA) = {.in_, .out} := rfl

lemma compl_in : ({.in_}ᶜ : Set EA) = {.out} := by
  ext x; cases x <;> simp

instance probPM (r : MixedProfile A) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure; infer_instance

/-- Probability of entry. -/
def xIn (r : MixedProfile A) : ℝ := ((r 0 : Measure EA) {.in_}).toReal

lemma xIn_nonneg (r : MixedProfile A) : 0 ≤ xIn r := ENNReal.toReal_nonneg
lemma xIn_le_one (r : MixedProfile A) : xIn r ≤ 1 := by
  unfold xIn; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma out_toReal (r : MixedProfile A) : ((r 0 : Measure EA) {.out}).toReal = 1 - xIn r := by
  unfold xIn
  rw [← compl_in, prob_compl_eq_one_sub (measurableSet_singleton _),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

lemma pm_singleton (r : MixedProfile A) (x : ∀ i, A i) :
    (profileMeasure r) {x} = (r 0 : Measure EA) {x 0} := by
  unfold profileMeasure
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_one]

lemma expect_eq (r : MixedProfile A) (g : (∀ i, A i) → ℝ) :
    StageGame.expect r g = xIn r * g (fun _ => .in_) + (1 - xIn r) * g (fun _ => .out) := by
  unfold StageGame.expect
  rw [integral_fintype _]
  swap; · exact Integrable.of_finite
  rw [← (Equiv.funUnique (Fin 1) EA).symm.sum_comp]
  rw [univ_EA, Finset.sum_pair (by decide)]
  simp only [Measure.real, Equiv.funUnique_symm_apply, smul_eq_mul]
  rw [pm_singleton, pm_singleton]
  simp only [uniqueElim_const]
  rw [out_toReal]; rfl

variable {δ ε η : ℝ}

abbrev G (δ ε η : ℝ) := game δ ε η
abbrev E (δ ε η : ℝ) := (game δ ε η).toEnv

def acc (δ ε η : ℝ) : (E δ ε η).C := (E δ ε η).zero

lemma mem_C (c : ℝ) : c ∈ (G δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma C_cases (c : (E δ ε η).C) : c = acc δ ε η ∨ c = fight δ ε η := by
  obtain ⟨x, hx⟩ := c
  rcases (mem_C (δ := δ) (ε := ε) (η := η) x).1 hx with rfl | rfl
  · left; rfl
  · right; rfl

lemma acc_ne_fight : acc δ ε η ≠ fight δ ε η := by
  intro h; have := congrArg Subtype.val h; simp [acc, fight, Env.zero] at this

lemma inc_fight : incumbentOf ((fight δ ε η : (E δ ε η).C) : ℝ) = .fight := by
  simp [fight, incumbentOf]
lemma inc_acc : incumbentOf ((acc δ ε η : (E δ ε η).C) : ℝ) = .accommodate := by
  simp [acc, Env.zero, incumbentOf]

/-- Survival rate after no entry. -/
def sOut (η : ℝ) (c : IncumbentAction) : ℝ := survival ε η .out c

lemma surv_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).surv r c = xIn r * ε + (1 - xIn r) * survival ε η .out (incumbentOf c) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c) = _
  rw [expect_eq]; rfl

lemma survSig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) :
    (E δ ε η).survSig r c y = (E δ ε η).surv r c := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).ρ a c y) =
    StageGame.expect r (fun a => (G δ ε η).f a c)
  simp [G, game]

lemma sig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) : (E δ ε η).sig r c y = 1 := by
  show StageGame.expect r (fun a => (G δ ε η).ρ a c y) = _
  rw [expect_eq]; simp [G, game]

lemma pay_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).pay r c = xIn r * (ε * incumbentPayoff δ .in_ (incumbentOf c)) +
      (1 - xIn r) * (survival ε η .out (incumbentOf c) * incumbentPayoff δ .out (incumbentOf c)) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).v a c) = _
  rw [expect_eq]; rfl

lemma pay_fight (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) = (1 - xIn r) * ((1 - η) * (2 - δ)) := by
  rw [pay_eq, inc_fight]; simp [incumbentPayoff, survival]

lemma pay_acc (r : MixedProfile A) :
    (E δ ε η).pay r (acc δ ε η) = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) := by
  rw [pay_eq, inc_acc]; simp [incumbentPayoff, survival]; ring

lemma surv_fight (r : MixedProfile A) :
    (E δ ε η).surv r (fight δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η) := by
  rw [surv_eq, inc_fight]; rfl

lemma surv_acc (r : MixedProfile A) :
    (E δ ε η).surv r (acc δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η / 2) := by
  rw [surv_eq, inc_acc]; rfl

/-! ## The entrant's best replies -/

lemma tsum_C (g : (E δ ε η).C → ℝ) :
    ∑' c, g c = g (acc δ ε η) + g (fight δ ε η) := by
  rw [tsum_eq_sum (s := {acc δ ε η, fight δ ε η})]
  · rw [Finset.sum_pair acc_ne_fight]
  · intro c hc
    rcases C_cases c with rfl | rfl <;> simp at hc

/-- Probability the unconditional long-run action is Fight. -/
def gF (γ : PMF (E δ ε η).C) : ℝ := (γ (fight δ ε η)).toReal

lemma gacc (γ : PMF (E δ ε η).C) : (γ (acc δ ε η)).toReal = 1 - gF γ := by
  have h1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  rw [tsum_C] at h1
  unfold gF; linarith

lemma dev_eq (α : MixedProfile A) (γ : PMF (E δ ε η).C) (b : EA) :
    (G δ ε η).devPayoff 0 α γ b = (match b with | .in_ => 1 - 2 * gF γ | .out => 0) := by
  unfold StageGame.devPayoff
  show ∑' c : (E δ ε η).C, (γ c).toReal *
    ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α) = _
  rw [tsum_C]
  have hconst : ∀ c : (E δ ε η).C, ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α)
      = entrantPayoff b (incumbentOf c) := by
    intro c; simp [G, game]
  rw [hconst, hconst, gacc, inc_acc, inc_fight]
  unfold gF
  cases b <;> simp [entrantPayoff] <;> ring

lemma mem_support_iff (μ : Measure EA) (b : EA) : b ∈ μ.support ↔ 0 < μ {b} := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h; exact h {b} ((isOpen_discrete _).mem_nhds rfl)
  · intro h U hU
    exact lt_of_lt_of_le h (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

lemma in_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.in_} ↔ 0 < xIn α := by
  unfold xIn
  constructor
  · intro h; exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  · intro h; exact (ENNReal.toReal_pos_iff.1 h).1

lemma out_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.out} ↔ xIn α < 1 := by
  have := out_toReal α
  constructor
  · intro h
    have : 0 < ((α 0 : Measure EA) {.out}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    linarith
  · intro h
    have h2 : 0 < ((α 0 : Measure EA) {.out}).toReal := by linarith
    exact (ENNReal.toReal_pos_iff.1 h2).1

lemma mem_nash (α : MixedProfile A) (γ : PMF (E δ ε η).C) :
    α ∈ (E δ ε η).resp γ ↔ (gF γ < 1 / 2 → xIn α = 1) ∧ (1 / 2 < gF γ → xIn α = 0) := by
  have hx0 := xIn_nonneg α
  have hx1 := xIn_le_one α
  constructor
  · intro h
    have h0 := h 0
    constructor
    · intro hg
      by_contra hne
      have hlt : xIn α < 1 := lt_of_le_of_ne hx1 hne
      have hmem : EntrantAction.out ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((out_pos α).2 hlt)
      have := h0 hmem .in_
      rw [dev_eq, dev_eq] at this; simp at this; linarith
    · intro hg
      by_contra hne
      have hlt : 0 < xIn α := lt_of_le_of_ne hx0 (Ne.symm hne)
      have hmem : EntrantAction.in_ ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((in_pos α).2 hlt)
      have := h0 hmem .out
      rw [dev_eq, dev_eq] at this; simp at this; linarith
  · rintro ⟨h1, h2⟩ i b hb b'
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [mem_support_iff] at hb
    cases b
    · have hx : 0 < xIn α := (in_pos α).1 hb
      have : gF γ ≤ 1 / 2 := by
        by_contra hc; push_neg at hc; have := h2 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith
    · have hx : xIn α < 1 := (out_pos α).1 hb
      have : 1 / 2 ≤ gF γ := by
        by_contra hc; push_neg at hc; have := h1 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith

/-! ## Pure profiles and static computations -/

def prof (b : EA) : MixedProfile A := fun _ => ⟨Measure.dirac b, inferInstance⟩

lemma xIn_prof_in : xIn (prof .in_) = 1 := by simp [xIn, prof]
lemma xIn_prof_out : xIn (prof .out) = 0 := by simp [xIn, prof]

lemma gF_pure_fight : @gF δ ε η (PMF.pure (fight δ ε η)) = 1 := by
  unfold gF; simp

lemma gF_pure_acc : @gF δ ε η (PMF.pure (acc δ ε η)) = 0 := by
  unfold gF
  rw [PMF.pure_apply, if_neg]
  · simp
  · intro h; exact acc_ne_fight h.symm

lemma nash_fight_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (fight δ ε η)) ↔ xIn α = 0 := by
  rw [mem_nash, gF_pure_fight]; constructor
  · rintro ⟨-, h⟩; exact h (by norm_num)
  · intro h; exact ⟨fun h' => by norm_num at h', fun _ => h⟩

lemma nash_acc_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (acc δ ε η)) ↔ xIn α = 1 := by
  rw [mem_nash, gF_pure_acc]; constructor
  · rintro ⟨h, -⟩; exact h (by norm_num)
  · intro h; exact ⟨fun _ => h, fun h' => by norm_num at h'⟩

lemma sInf_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sInf (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csInf_singleton]

lemma sSup_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sSup (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csSup_singleton]

/-- `V̄₀ = 2ε/(1-ε)`. -/
def V0 (ε : ℝ) : ℝ := 2 * ε / (1 - ε)

lemma rv_fight (r : MixedProfile A) (hr : xIn r = 0) (hη : 0 < η) :
    (E δ ε η).repeatedValue 1 r (fight δ ε η) = K δ η := by
  unfold Env.repeatedValue
  rw [pay_fight, surv_fight, hr, K]
  have : (1 : ℝ) - 1 * ((0 : ℝ) * ε + (1 - 0) * (1 - η)) = η := by ring
  rw [this]; ring

lemma rv_acc (r : MixedProfile A) (hr : xIn r = 1) :
    (E δ ε η).repeatedValue 1 r (acc δ ε η) = V0 ε := by
  unfold Env.repeatedValue
  rw [pay_acc, surv_acc, hr, V0]; ring_nf

lemma lowerResp_fight (hη : 0 < η) : (E δ ε η).lowerResp 1 (fight δ ε η) = K δ η :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma upperResp_fight (hη : 0 < η) : (E δ ε η).upperResp 1 (fight δ ε η) = K δ η :=
  sSup_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma lowerResp_acc : (E δ ε η).lowerResp 1 (acc δ ε η) = V0 ε :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

lemma upperResp_acc : (E δ ε η).upperResp 1 (acc δ ε η) = V0 ε :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

/-- Standing parameter facts. -/
structure Params (δ ε η : ℝ) : Prop where
  hδ0 : 0 < δ
  hδ1 : δ < 1
  hε : 0 < ε
  hη : 0 < η
  hη3 : 2 / 3 ≤ 1 - η
  hεs : ε < epsilonS δ η

lemma Params.K_pos (h : Params δ ε η) : 0 < K δ η := by
  unfold K; have := h.hη; have := h.hδ1; have := h.hη3
  apply div_pos _ h.hη; apply mul_pos <;> linarith

lemma Params.eps_lt_one (h : Params δ ε η) : ε < 1 := by
  have hK := h.K_pos
  have : epsilonS δ η < 1 := by
    unfold epsilonS; rw [div_lt_one (by linarith)]; linarith
  linarith [h.hεs]

lemma Params.V0_lt_K (h : Params δ ε η) : V0 ε < K δ η := by
  have hK := h.K_pos
  have h1 := h.eps_lt_one
  have h2 := h.hεs
  unfold epsilonS at h2
  rw [lt_div_iff₀ (by linarith)] at h2
  unfold V0; rw [div_lt_iff₀ (by linarith)]; linarith

lemma Params.V0_nonneg (h : Params δ ε η) : 0 ≤ V0 ε := by
  unfold V0; have := h.eps_lt_one; have := h.hε; apply div_nonneg <;> linarith

lemma Params.eps_lt_surv (h : Params δ ε η) : ε < 1 - η := by
  -- ε < ε_s = K/(K+2) ≤ 1 - η
  have hK := h.K_pos
  have h2 := h.hεs
  have : epsilonS δ η ≤ 1 - η := by
    unfold epsilonS
    rw [div_le_iff₀ (by linarith)]
    unfold K
    have hη := h.hη
    have : (1 - η) * (2 - δ) / η * η = (1 - η) * (2 - δ) := by field_simp
    nlinarith [h.hδ0, h.hη3]
  linarith

/-- Part (a): the lower Stackelberg action is Fight. -/
theorem stackelberg (h : Params δ ε η) :
    (E δ ε η).stackelbergActions 1 = {fight δ ε η} := by
  ext c
  simp only [Env.stackelbergActions, Env.IsLowerStackelbergAction, Set.mem_setOf_eq,
    Set.mem_singleton_iff]
  constructor
  · intro hc
    rcases C_cases c with rfl | rfl
    · exfalso
      have := hc (fight δ ε η)
      rw [lowerResp_fight h.hη, lowerResp_acc] at this
      linarith [h.V0_lt_K]
    · rfl
  · rintro rfl d
    rcases C_cases d with rfl | rfl
    · rw [lowerResp_fight h.hη, lowerResp_acc]; exact h.V0_lt_K.le
    · exact le_refl _

/-! ## Part (b): monotonicity -/

lemma xIn_inj : Function.Injective (xIn : MixedProfile A → ℝ) := by
  intro α β h
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have := h; unfold xIn at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 this
  · have h2 : ((α 0 : Measure EA) {.out}).toReal = ((β 0 : Measure EA) {.out}).toReal := by
      rw [out_toReal, out_toReal, h]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 h2

def profOrder : LinearOrder (MixedProfile A) := LinearOrder.lift' xIn xIn_inj

lemma clip_mono {a b : ℝ} (h : a ≤ b) : clip01 a ≤ clip01 b := by
  unfold clip01; exact max_le_max (le_refl _) (min_le_min (le_refl _) h)

lemma coin_true (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma coin_false (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma clip_nonneg (β : ℝ) : 0 ≤ clip01 β := le_max_left _ _
lemma clip_le_one (β : ℝ) : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma gF_binary_fight (β : ℝ) :
    gF ((E δ ε η).binary β (fight δ ε η)) = clip01 β := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  rw [if_neg hne, coin_true, add_zero, ENNReal.toReal_ofReal (clip_nonneg β)]

lemma gF_binary_acc (β : ℝ) :
    gF ((E δ ε η).binary β (acc δ ε η)) = 0 := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  have hne' : (fight δ ε η) ≠ acc δ ε η := fun h => acc_ne_fight h.symm
  rw [if_neg hne', if_neg hne]; simp

lemma gF_binary_mono (c : (E δ ε η).C) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    gF ((E δ ε η).binary β₁ c) ≤ gF ((E δ ε η).binary β₂ c) := by
  rcases C_cases c with rfl | rfl
  · rw [gF_binary_acc, gF_binary_acc]
  · rw [gF_binary_fight, gF_binary_fight]; exact clip_mono h

theorem monotone (h : Params δ ε η) : (G δ ε η).Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  have heps := h.eps_lt_surv
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show (E δ ε η).surv β c < (E δ ε η).surv α c
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · have : ε < 1 - η / 2 := by linarith [h.hη]
      rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · simp [G, game, inc_acc, incumbentPayoff]; linarith
    · simp [G, game, inc_fight, incumbentPayoff]
      nlinarith [h.hδ1]
  · intro β₁ _ β₂ _ hβ s hs t ht
    have hg := gF_binary_mono (δ := δ) (ε := ε) (η := η) c hβ
    rcases le_total s t with hst | hts
    · rw [inf_eq_left.2 hst, sup_eq_right.2 hst]; exact ⟨hs, ht⟩
    · rcases eq_or_lt_of_le hts with heq | hlt'
      · rw [heq, inf_idem, sup_idem]; exact ⟨hs, heq ▸ ht⟩
      · rw [inf_eq_right.2 hts, sup_eq_left.2 hts]
        rw [hlt] at hlt'
        have hs' := (mem_nash (δ := δ) (ε := ε) (η := η) s _).1 hs
        have ht' := (mem_nash (δ := δ) (ε := ε) (η := η) t _).1 ht
        have g2 : gF ((E δ ε η).binary β₂ c) ≤ 1 / 2 := by
          by_contra hc; push Not at hc; have := hs'.2 hc; linarith [xIn_nonneg t]
        have g1 : 1 / 2 ≤ gF ((E δ ε η).binary β₁ c) := by
          by_contra hc; push Not at hc; have := ht'.1 hc; linarith [xIn_le_one s]
        constructor
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith

end

end ReputationExit.CSAux



namespace ReputationExit.ValueAux

open Filter Topology

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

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

end ReputationExit.ValueAux

namespace ReputationExit

lemma mixBelief_apply {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [CSAux.coin_true, CSAux.coin_false]

end ReputationExit



namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux

noncomputable section

variable {δ ε η : ℝ}

/-! ## Bounds -/

lemma pay_nonneg (h : Params δ ε η) (r : MixedProfile A) (c : (E δ ε η).C) :
    0 ≤ (E δ ε η).pay r c := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  have := h.hη3; have := h.hδ1; have := h.hε
  rcases C_cases c with rfl | rfl
  · rw [pay_acc]; nlinarith
  · rw [pay_fight]
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

lemma pay_le (h : Params δ ε η) (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).pay r c ≤ 2 := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  have := h.hη3; have := h.hδ0; have := h.hη; have := h.eps_lt_surv
  rcases C_cases c with rfl | rfl
  · rw [pay_acc]; nlinarith
  · rw [pay_fight]
    have := h.hδ1
    have h1 : (1 - η) * (2 - δ) ≤ 2 := by nlinarith
    have h2 : 0 ≤ (1 - η) * (2 - δ) := mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma surv_nonneg (h : Params δ ε η) (r : MixedProfile A) (c : (E δ ε η).C) :
    0 ≤ (E δ ε η).surv r c := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  have := h.hη3; have := h.hε
  rcases C_cases c with rfl | rfl
  · rw [surv_acc]; nlinarith
  · rw [surv_fight]; nlinarith

lemma surv_le (h : Params δ ε η) (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).surv r c ≤ 1 - η / 2 := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  have := h.hη; have := h.eps_lt_surv
  rcases C_cases c with rfl | rfl
  · rw [surv_acc]; nlinarith
  · rw [surv_fight]; nlinarith

lemma bounds (h : Params δ ε η) : Bounds (E δ ε η) 1 (1 - η / 2) 2 where
  hδ := zero_le_one
  hq := by have := h.hη3; linarith
  hB := by norm_num
  hss r c y := by rw [survSig_eq]; exact surv_nonneg h r c
  hsum r c := by simp [survSig_eq, surv_le h r c]
  hpay r c := by rw [abs_of_nonneg (pay_nonneg h r c)]; exact pay_le h r c

lemma hdq (h : Params δ ε η) : (1 : ℝ) * (1 - η / 2) < 1 := by have := h.hη; linarith

/-- One-step value: `pay + surv · W`. -/
lemma bell_unit (r : MixedProfile A) (c : (E δ ε η).C) (W : ℝ) (hist : (E δ ε η).History)
    (V : (E δ ε η).History → ℝ) (hV : V (hist ++ [((), c)]) = W) :
    (E δ ε η).pay r c + 1 * ∑ y, (E δ ε η).survSig r c y * V (hist ++ [(y, c)]) =
      (E δ ε η).pay r c + (E δ ε η).surv r c * W := by
  simp [survSig_eq, hV]

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

/-! ## Unconditional fight probability under beliefs -/

lemma gF_mix (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF (E δ ε η).C) :
    gF (mixBelief μ τ (fight δ ε η)) = μ * gF τ + (1 - μ) := by
  unfold gF
  rw [mixBelief_apply, clip_eq μ h0 h1]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma gF_pure_fight' : gF (PMF.pure (fight δ ε η)) = 1 := gF_pure_fight
lemma gF_pure_acc' : gF (PMF.pure (acc δ ε η)) = 0 := gF_pure_acc

/-! ## Revealed and clean histories -/

def Revealed (hist : (E δ ε η).History) : Prop := ∃ x ∈ hist, x.2 ≠ fight δ ε η

lemma revealed_append (hist : (E δ ε η).History) (c : (E δ ε η).C) :
    Revealed (hist ++ [((), c)]) ↔ Revealed hist ∨ c = acc δ ε η := by
  unfold Revealed
  constructor
  · rintro ⟨x, hx, hne⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, hne⟩
    · rw [List.mem_singleton] at hx; subst hx
      right; rcases C_cases c with h | h
      · exact h
      · exact absurd h hne
  · rintro (⟨x, hx, hne⟩ | rfl)
    · exact ⟨x, List.mem_append_left _ hx, hne⟩
    · exact ⟨((), acc δ ε η), by simp, acc_ne_fight⟩

lemma revealed_ext {hist : (E δ ε η).History} (hr : Revealed hist) (g : (E δ ε η).History) :
    Revealed (hist ++ g) := by
  obtain ⟨x, hx, hne⟩ := hr; exact ⟨x, List.mem_append_left _ hx, hne⟩

lemma not_revealed_nil : ¬ Revealed ([] : (E δ ε η).History) := by simp [Revealed]

lemma get_fight {hist : (E δ ε η).History} (hh : ¬ Revealed hist) (s : Fin hist.length) :
    (hist.get s).2 = fight δ ε η := by
  by_contra hne; exact hh ⟨hist.get s, List.get_mem _ _, hne⟩

/-! ## Trembles of pure strategies -/

def eps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this; exact this

lemma mixTwo_left' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd, coin_true, coin_false, clip_eq β h0 h1]

lemma mixTwo_right' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd.symm, coin_true, coin_false, clip_eq β h0 h1]

def other (c : (E δ ε η).C) : (E δ ε η).C := if c = fight δ ε η then acc δ ε η else fight δ ε η

lemma other_ne (c : (E δ ε η).C) : c ≠ other c := by
  unfold other; split_ifs with h
  · rw [h]; exact fun h' => acc_ne_fight h'.symm
  · exact h

lemma eq_or_other (c d : (E δ ε η).C) : d = c ∨ d = other c := by
  unfold other
  rcases C_cases c with rfl | rfl <;> rcases C_cases d with rfl | rfl <;>
    simp [acc_ne_fight, Ne.symm acc_ne_fight]

/-- Tremble of a pure strategy `act`. -/
def tr (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History) :
    PMF (E δ ε η).C :=
  mixTwo (1 - eps n) (act hist) (other (act hist))

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_val (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) : (tr act n hist c).toReal = if c = act hist then 1 - eps n else eps n := by
  unfold tr
  rcases eq_or_other (act hist) c with rfl | rfl
  · rw [mixTwo_left' _ (b0 n) (b1 n) _ _ (other_ne _), ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · rw [mixTwo_right' _ (b0 n) (b1 n) _ _ (other_ne _),
      ENNReal.toReal_ofReal (by linarith [b1 n]), if_neg (other_ne _).symm]
    ring

lemma tr_pos (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) : 0 < tr act n hist c := by
  have : 0 < (tr act n hist c).toReal := by
    rw [tr_val]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact (ENNReal.toReal_pos_iff.mp this).1

lemma tr_le_one (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) : (tr act n hist c).toReal ≤ 1 := by
  rw [tr_val]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma tr_tendsto (act : (E δ ε η).History → (E δ ε η).C) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) :
    Tendsto (fun n => (tr act n hist c).toReal) atTop (𝓝 ((PMF.pure (act hist)) c).toReal) := by
  simp_rw [tr_val]
  by_cases hc : c = act hist
  · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
  · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
    exact eps_tendsto

lemma lik_pos (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History) :
    0 < (E δ ε η).actionLik (tr act n) hist := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ => ENNReal.toReal_pos (tr_pos act n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_le_one (act : (E δ ε η).History → (E δ ε η).C) (n : ℕ) (hist : (E δ ε η).History) :
    (E δ ε η).actionLik (tr act n) hist ≤ 1 := by
  unfold Env.actionLik
  exact Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one act n _ _)

lemma lik_committed_revealed {hist : (E δ ε η).History} (hr : Revealed hist) :
    (E δ ε η).actionLik (Env.committed (fight δ ε η)) hist = 0 := by
  obtain ⟨x, hx, hne⟩ := hr
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs]
  rw [PMF.pure_apply, if_neg hne]; simp

lemma lik_committed_clean {hist : (E δ ε η).History} (hr : ¬ Revealed hist) :
    (E δ ε η).actionLik (Env.committed (fight δ ε η)) hist = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_fight hr s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma post_revealed (act : (E δ ε η).History → (E δ ε η).C) (p : ℝ) (hp : 0 < p) (n : ℕ)
    {hist : (E δ ε η).History} (hr : Revealed hist) :
    (E δ ε η).actionPosterior p (tr act n) (fight δ ε η) hist = 1 := by
  unfold Env.actionPosterior
  rw [lik_committed_revealed hr, mul_zero, add_zero]
  exact div_self (mul_pos hp (lik_pos act n hist)).ne'

lemma post_clean (act : (E δ ε η).History → (E δ ε η).C) (p : ℝ) (n : ℕ)
    {hist : (E δ ε η).History} (hr : ¬ Revealed hist) :
    (E δ ε η).actionPosterior p (tr act n) (fight δ ε η) hist =
      p * (E δ ε η).actionLik (tr act n) hist /
        (p * (E δ ε η).actionLik (tr act n) hist + (1 - p)) := by
  unfold Env.actionPosterior
  rw [lik_committed_clean hr, mul_one]

/-! ## Bayes' rule for pure strategies -/

lemma histProb_eq (τ : (E δ ε η).History → PMF (E δ ε η).C)
    (σS : (E δ ε η).History → MixedProfile A) (hist : (E δ ε η).History) :
    (E δ ε η).histProb τ σS hist = (E δ ε η).actionLik τ hist := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [sig_eq]

lemma bayes_revealed (σ : (E δ ε η).Strategy) (p : ℝ) {hist : (E δ ε η).History}
    (hr : Revealed hist) (hpos : 0 < (E δ ε η).uncondProb p σ (fight δ ε η) hist) :
    (E δ ε η).bayes p σ (fight δ ε η) hist = 1 := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq] at hpos ⊢
  rw [lik_committed_revealed hr] at *
  simp only [mul_zero, add_zero] at hpos ⊢
  exact div_self hpos.ne'

lemma bayes_clean (σ : (E δ ε η).Strategy) (p : ℝ) {hist : (E δ ε η).History}
    (hr : ¬ Revealed hist) :
    (E δ ε η).bayes p σ (fight δ ε η) hist =
      p * (E δ ε η).actionLik σ.long hist / (p * (E δ ε η).actionLik σ.long hist + (1 - p)) := by
  unfold Env.bayes Env.uncondProb
  simp only [histProb_eq]
  rw [lik_committed_clean hr, mul_one]

/-! ## Constants -/

/-- `a* = (1-η/2)(2+V̄₀)`, the value of accommodating against no entry. -/
def astar (ε η : ℝ) : ℝ := (1 - η / 2) * (2 + V0 ε)

lemma V0_fix (h : Params δ ε η) : ε * (2 + V0 ε) = V0 ε := by
  have := h.eps_lt_one
  have hne : (1 - ε) ≠ 0 := by linarith
  unfold V0; field_simp; ring

lemma two_V0 (h : Params δ ε η) : 2 + V0 ε = 2 / (1 - ε) := by
  have := h.eps_lt_one
  have hne : (1 - ε) ≠ 0 := by linarith
  unfold V0; field_simp; ring

end

end ReputationExit.CSAux



namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux

noncomputable section

variable {δ ε η : ℝ}

/-! ## Constants under `ε < ε̄` -/

lemma K_rec (h : Params δ ε η) : (1 - η) * (2 - δ) + (1 - η) * K δ η = K δ η := by
  have := h.hη
  unfold K; field_simp; ring

lemma two_lt_K (h : Params δ ε η) (hbar : ε < epsilonBar δ η) : 2 + V0 ε < K δ η := by
  have hK := h.K_pos
  have he := h.eps_lt_one
  rw [two_V0 h, div_lt_iff₀ (by linarith)]
  unfold epsilonBar at hbar
  have : 2 / K δ η < 1 - ε := by linarith
  rw [div_lt_iff₀ hK] at this; linarith

lemma astar_lt_K (h : Params δ ε η) (hbar : ε < epsilonBar δ η) : astar ε η < K δ η := by
  have := two_lt_K h hbar
  have h0 : 0 ≤ 2 + V0 ε := by linarith [h.V0_nonneg]
  unfold astar; have := h.hη; nlinarith

lemma pay_in_acc : (E δ ε η).pay (prof .in_) (acc δ ε η) = 2 * ε := by
  rw [pay_acc, xIn_prof_in]; ring
lemma pay_in_fight : (E δ ε η).pay (prof .in_) (fight δ ε η) = 0 := by
  rw [pay_fight, xIn_prof_in]; ring
lemma pay_out_acc : (E δ ε η).pay (prof .out) (acc δ ε η) = 2 * (1 - η / 2) := by
  rw [pay_acc, xIn_prof_out]; ring
lemma pay_out_fight : (E δ ε η).pay (prof .out) (fight δ ε η) = (1 - η) * (2 - δ) := by
  rw [pay_fight, xIn_prof_out]; ring
lemma surv_in (c : (E δ ε η).C) : (E δ ε η).surv (prof .in_) c = ε := by
  rcases C_cases c with rfl | rfl
  · rw [surv_acc, xIn_prof_in]; ring
  · rw [surv_fight, xIn_prof_in]; ring
lemma surv_out_acc : (E δ ε η).surv (prof .out) (acc δ ε η) = 1 - η / 2 := by
  rw [surv_acc, xIn_prof_out]; ring
lemma surv_out_fight : (E δ ε η).surv (prof .out) (fight δ ε η) = 1 - η := by
  rw [surv_fight, xIn_prof_out]; ring

lemma nash_in (γ : PMF (E δ ε η).C) (hg : gF γ < 1 / 2) : prof .in_ ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun _ => xIn_prof_in, fun h' => by linarith⟩

lemma nash_out (γ : PMF (E δ ε η).C) (hg : 1 / 2 < gF γ) : prof .out ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun h' => by linarith, fun _ => xIn_prof_out⟩

/-! ## Clause (1): a Markov equilibrium with payoff `K` -/

section Clause1

variable (p : ℝ)

open Classical in
def act1 (hist : (E δ ε η).History) : (E δ ε η).C := if Revealed hist then acc δ ε η else fight δ ε η

open Classical in
def mu1 (hist : (E δ ε η).History) : ℝ := if Revealed hist then 1 else p

open Classical in
def sig1 : (E δ ε η).Strategy where
  long hist := PMF.pure (act1 hist)
  short hist := if Revealed hist then prof .in_ else prof .out

open Classical in
def V1 (hist : (E δ ε η).History) : ℝ := if Revealed hist then V0 ε else K δ η

variable {p}

lemma V1_abs (h : Params δ ε η) (hist : (E δ ε η).History) :
    |V1 (δ := δ) (ε := ε) (η := η) hist| ≤ K δ η + V0 ε := by
  have := h.V0_nonneg; have := h.K_pos
  unfold V1; split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma X1_le (h : Params δ ε η) (hbar : ε < epsilonBar δ η) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) :
    (E δ ε η).pay ((sig1 (δ := δ) (ε := ε) (η := η)).short hist) c +
      1 * ∑ y, (E δ ε η).survSig (sig1.short hist) c y * V1 (hist ++ [(y, c)]) ≤ V1 hist := by
  rw [bell_unit _ c (V1 (hist ++ [((), c)])) hist V1 rfl]
  have hV0 := h.V0_nonneg
  by_cases hr : Revealed hist
  · have hr' : Revealed (hist ++ [((), c)]) := revealed_ext hr _
    simp only [sig1, V1, hr, hr', if_true]
    rw [surv_in]
    rcases C_cases c with rfl | rfl
    · rw [pay_in_acc]; linarith [V0_fix h]
    · rw [pay_in_fight]; have := h.hε; have := h.eps_lt_one; nlinarith
  · simp only [sig1, V1, hr, if_false]
    rcases C_cases c with rfl | rfl
    · have hr' : Revealed (hist ++ [((), acc δ ε η)]) := (revealed_append _ _).2 (Or.inr rfl)
      simp only [hr', if_true]
      rw [pay_out_acc, surv_out_acc]
      have := astar_lt_K h hbar; unfold astar at this; linarith
    · have hr' : ¬ Revealed (hist ++ [((), fight δ ε η)]) := by
        rw [revealed_append]; push Not; exact ⟨hr, fun h' => acc_ne_fight h'.symm⟩
      simp only [hr', if_false]
      rw [pay_out_fight, surv_out_fight, K_rec h]

lemma X1_choice (h : Params δ ε η) (hist : (E δ ε η).History) :
    V1 hist ≤ ∑' c, ((sig1 (δ := δ) (ε := ε) (η := η)).long hist c).toReal *
      ((E δ ε η).pay (sig1.short hist) c +
        1 * ∑ y, (E δ ε η).survSig (sig1.short hist) c y * V1 (hist ++ [(y, c)])) := by
  simp only [sig1]
  rw [w_pure, bell_unit _ _ (V1 (hist ++ [((), act1 hist)])) hist V1 rfl]
  by_cases hr : Revealed hist
  · have ha : act1 hist = acc δ ε η := by simp [act1, hr]
    have hr' : Revealed (hist ++ [((), acc δ ε η)]) := revealed_ext hr _
    rw [ha]
    have e1 : V1 (hist ++ [((), acc δ ε η)]) = V0 ε := by simp [V1, hr']
    have e2 : V1 hist = V0 ε := by simp [V1, hr]
    simp only [hr, if_true]
    rw [e1, e2, surv_in, pay_in_acc]; linarith [V0_fix h]
  · have ha : act1 hist = fight δ ε η := by simp [act1, hr]
    have hr' : ¬ Revealed (hist ++ [((), fight δ ε η)]) := by
      rw [revealed_append]; push Not; exact ⟨hr, fun h' => acc_ne_fight h'.symm⟩
    rw [ha]
    have e1 : V1 (hist ++ [((), fight δ ε η)]) = K δ η := by simp [V1, hr']
    have e2 : V1 hist = K δ η := by simp [V1, hr]
    simp only [hr, if_false]
    rw [e1, e2, pay_out_fight, surv_out_fight, K_rec h]

lemma cont1 (h : Params δ ε η) (hbar : ε < epsilonBar δ η) (hist : (E δ ε η).History) :
    (E δ ε η).contValue 1 (sig1 (δ := δ) (ε := ε) (η := η)).long sig1.short hist = V1 hist := by
  have hK : 0 ≤ K δ η + V0 ε := by linarith [h.K_pos, h.V0_nonneg]
  have h1 := cont_le_V (E δ ε η) (bounds h) (hdq h) sig1.long sig1.short V1 _ hK (V1_abs h)
    (fun hist => w_le_const _ _ _ (V1 hist)
      (bell_abs (E δ ε η) (bounds h) _ V1 hist _ hK (V1_abs h)) (X1_le h hbar hist)) hist
  have h2 := V_le_cont (E δ ε η) (bounds h) (hdq h) sig1.long sig1.short V1 _ hK
    (V1_abs h) (fun hist => X1_choice h hist) hist
  linarith

lemma seq1 (h : Params δ ε η) (hbar : ε < epsilonBar δ η) (hist : (E δ ε η).History)
    (τ : (E δ ε η).History → PMF (E δ ε η).C) :
    (E δ ε η).contValue 1 τ (sig1 (δ := δ) (ε := ε) (η := η)).short hist ≤
      (E δ ε η).contValue 1 sig1.long sig1.short hist := by
  have hK : 0 ≤ K δ η + V0 ε := by linarith [h.K_pos, h.V0_nonneg]
  have h1 := cont_le_V (E δ ε η) (bounds h) (hdq h) τ sig1.short V1 _ hK (V1_abs h)
    (fun hist => w_le_const (τ hist) _ _ (V1 hist)
      (bell_abs (E δ ε η) (bounds h) _ V1 hist _ hK (V1_abs h)) (X1_le h hbar hist)) hist
  rw [cont1 h hbar]; exact h1

lemma pay1 (h : Params δ ε η) (hbar : ε < epsilonBar δ η) :
    (E δ ε η).eqPayoff 1 (sig1 (δ := δ) (ε := ε) (η := η)) = K δ η := by
  unfold Env.eqPayoff; rw [cont1 h hbar]; simp [V1, not_revealed_nil]

lemma take_clean {hist : (E δ ε η).History} (hr : ¬ Revealed hist) (s : ℕ) :
    ¬ Revealed (hist.take s) := by
  rintro ⟨x, hx, hne⟩; exact hr ⟨x, List.mem_of_mem_take hx, hne⟩

lemma nash1 (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hist : (E δ ε η).History) :
    (sig1 (δ := δ) (ε := ε) (η := η)).short hist ∈
      (E δ ε η).resp (mixBelief (mu1 p hist) (sig1.long hist) (fight δ ε η)) := by
  by_cases hr : Revealed hist
  · simp only [sig1, mu1, act1, hr, if_true]
    apply nash_in
    rw [gF_mix 1 zero_le_one le_rfl, gF_pure_acc]; norm_num
  · simp only [sig1, mu1, act1, hr, if_false]
    apply nash_out
    rw [gF_mix p hp.1.le hp.2.le, gF_pure_fight]; linarith

lemma lik1_clean {hist : (E δ ε η).History} (hr : ¬ Revealed hist) :
    (E δ ε η).actionLik (sig1 (δ := δ) (ε := ε) (η := η)).long hist = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have h1 : act1 (hist.take s) = fight δ ε η := by simp [act1, take_clean hr]
  simp only [sig1, h1, get_fight hr s, PMF.pure_apply, if_true, ENNReal.toReal_one]

lemma bayes1 (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hist : (E δ ε η).History)
    (hpos : 0 < (E δ ε η).uncondProb p (sig1 (δ := δ) (ε := ε) (η := η)) (fight δ ε η) hist) :
    mu1 p hist = (E δ ε η).bayes p sig1 (fight δ ε η) hist := by
  by_cases hr : Revealed hist
  · rw [bayes_revealed _ p hr hpos]; simp [mu1, hr]
  · rw [bayes_clean _ p hr, lik1_clean hr]; simp [mu1, hr]

lemma lik_tr1_clean (n : ℕ) {hist : (E δ ε η).History} (hr : ¬ Revealed hist) :
    (E δ ε η).actionLik (tr act1 n) hist = (1 - eps n) ^ hist.length := by
  unfold Env.actionLik
  rw [← Fin.prod_const]
  apply Finset.prod_congr rfl
  intro s _
  rw [tr_val, get_fight hr s]
  have h1 : act1 (hist.take s) = fight δ ε η := by simp [act1, take_clean hr]
  rw [h1, if_pos rfl]

lemma consistent1 (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (E δ ε η).IsConsistent (fight δ ε η) p (sig1 (δ := δ) (ε := ε) (η := η)) (mu1 p) := by
  refine ⟨tr act1, fun n hist c => tr_pos _ n hist c, fun hist c => tr_tendsto _ hist c,
    fun hist => ?_⟩
  by_cases hr : Revealed hist
  · simp only [post_revealed _ p hp.1 _ hr, mu1, hr, if_true]; exact tendsto_const_nhds
  · simp only [post_clean _ p _ hr, lik_tr1_clean _ hr, mu1, hr, if_false]
    have hL : Tendsto (fun n => (1 - eps n) ^ hist.length) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto).pow hist.length
      simpa using this
    have := (hL.const_mul p).div ((hL.const_mul p).add_const (1 - p)) (by simp)
    have e : p * 1 / (p * 1 + (1 - p)) = p := by ring
    rw [e] at this; exact this

lemma mpe1 (h : Params δ ε η) (hbar : ε < epsilonBar δ η) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (E δ ε η).IsMarkovPerfect (fight δ ε η) 1 p sig1 (mu1 p) := by
  refine ⟨⟨fun hist => ?_, fun hist τ => seq1 h hbar hist τ, nash1 hp, bayes1 hp,
    consistent1 hp⟩, ?_⟩
  · unfold mu1; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
  · intro g g' hm
    unfold mu1 at hm
    by_cases h1 : Revealed g <;> by_cases h2 : Revealed g'
    · simp [sig1, act1, h1, h2]
    · simp only [h1, h2, if_true, if_false] at hm; exact absurd hm.symm hp.2.ne
    · simp only [h1, h2, if_true, if_false] at hm; exact absurd hm hp.2.ne
    · simp [sig1, act1, h1, h2]

end Clause1

end

end ReputationExit.CSAux



namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux

noncomputable section

variable {δ ε η : ℝ}

/-- Verification from per-state Bellman inequalities for pure strategies. -/
lemma verify (h : Params δ ε η) (σ : (E δ ε η).Strategy) (V : (E δ ε η).History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, (E δ ε η).pay (σ.short g) c + (E δ ε η).surv (σ.short g) c * V (g ++ [((), c)])
      ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ (E δ ε η).pay (σ.short g) c + (E δ ε η).surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, (E δ ε η).contValue 1 τ σ.short g ≤ (E δ ε η).contValue 1 σ.long σ.short g) ∧
      (∀ g, (E δ ε η).contValue 1 σ.long σ.short g = V g) := by
  have hX : ∀ g c, (E δ ε η).pay (σ.short g) c +
      1 * ∑ y, (E δ ε η).survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      (E δ ε η).pay (σ.short g) c + (E δ ε η).surv (σ.short g) c * V (g ++ [((), c)]) :=
    fun g c => bell_unit _ c _ g V rfl
  have hup : ∀ τ g, (E δ ε η).contValue 1 τ σ.short g ≤ V g := fun τ g =>
    cont_le_V (E δ ε η) (bounds h) (hdq h) τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs (E δ ε η) (bounds h) _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ (E δ ε η).contValue 1 σ.long σ.short g := fun g =>
    V_le_cont (E δ ε η) (bounds h) (hdq h) σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  refine ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## Beliefs for clauses (2) and (3) -/

section Beliefs2

variable (p : ℝ)

open Classical in
def mu2 (hist : (E δ ε η).History) : ℝ :=
  if Revealed hist then 1 else if hist = [] then p else 0

variable {p}

lemma lik_first_zero (act : (E δ ε η).History → (E δ ε η).C) (hact : act [] = acc δ ε η)
    {hist : (E δ ε η).History} (hr : ¬ Revealed hist) (hne : hist ≠ []) :
    (E δ ε η).actionLik (fun g => PMF.pure (act g)) hist = 0 := by
  have hpos : 0 < hist.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  have : hist.take 0 = [] := List.take_zero
  simp only [this, hact, get_fight hr]
  rw [PMF.pure_apply, if_neg (fun h' => acc_ne_fight h'.symm)]; simp

lemma lik_tr_small (act : (E δ ε η).History → (E δ ε η).C) (hact : act [] = acc δ ε η) (n : ℕ)
    {hist : (E δ ε η).History} (hr : ¬ Revealed hist) (hne : hist ≠ []) :
    (E δ ε η).actionLik (tr act n) hist ≤ eps n := by
  have hpos : 0 < hist.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin hist.length))]
  have hf : (tr act n (hist.take (⟨0, hpos⟩ : Fin hist.length)) (hist.get ⟨0, hpos⟩).2).toReal
      = eps n := by
    have : hist.take 0 = [] := List.take_zero
    simp only [Fin.val_mk, this]
    rw [tr_val, get_fight hr, hact, if_neg (fun h' => acc_ne_fight h'.symm)]
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin hist.length),
      (tr act n (hist.take s) (hist.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one act n _ _)
  nlinarith [eps_pos n]

lemma consistent2 (act : (E δ ε η).History → (E δ ε η).C) (hact : act [] = acc δ ε η)
    (σ : (E δ ε η).Strategy) (hσ : ∀ g, σ.long g = PMF.pure (act g))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (E δ ε η).IsConsistent (fight δ ε η) p σ (mu2 p) := by
  refine ⟨tr act, fun n g c => tr_pos _ n g c, fun g c => by rw [hσ]; exact tr_tendsto _ g c,
    fun hist => ?_⟩
  by_cases hr : Revealed hist
  · simp only [post_revealed _ p hp.1 _ hr, mu2, hr, if_true]; exact tendsto_const_nhds
  · by_cases hne : hist = []
    · subst hne
      simp only [post_clean _ p _ hr, mu2, hr, if_false, if_true]
      simp [Env.actionLik]
    · simp only [post_clean _ p _ hr, mu2, hr, hne, if_false]
      have h1p : 0 < 1 - p := by linarith [hp.2]
      apply squeeze_zero (fun n => ?_) (fun n => ?_)
        ((eps_tendsto.const_mul (p / (1 - p))).trans (by simp))
      · have := lik_pos act n hist; have := hp.1; positivity
      · have h1 := lik_pos act n hist
        have h2 := lik_tr_small act hact n hr hne
        rw [div_le_iff₀ (by have := hp.1; positivity)]
        have : p * (E δ ε η).actionLik (tr act n) hist ≤ p * eps n :=
          mul_le_mul_of_nonneg_left h2 hp.1.le
        have h3 : 0 ≤ p / (1 - p) * eps n * (p * (E δ ε η).actionLik (tr act n) hist) := by
          have := hp.1; have := eps_pos n; positivity
        have h4 : p / (1 - p) * eps n * (1 - p) = p * eps n := by field_simp
        nlinarith

lemma bayes2 (act : (E δ ε η).History → (E δ ε η).C) (hact : act [] = acc δ ε η)
    (σ : (E δ ε η).Strategy) (hσ : ∀ g, σ.long g = PMF.pure (act g)) (hist : (E δ ε η).History)
    (hpos : 0 < (E δ ε η).uncondProb p σ (fight δ ε η) hist) :
    mu2 p hist = (E δ ε η).bayes p σ (fight δ ε η) hist := by
  by_cases hr : Revealed hist
  · rw [bayes_revealed _ p hr hpos]; simp [mu2, hr]
  · rw [bayes_clean _ p hr]
    have hl : σ.long = fun g => PMF.pure (act g) := funext hσ
    by_cases hne : hist = []
    · subst hne; simp [mu2, Env.actionLik]; intro h'; exact absurd h' hr
    · rw [hl, lik_first_zero act hact hr hne]; simp [mu2, hr, hne]

lemma mu2_range (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hist : (E δ ε η).History) :
    mu2 (δ := δ) (ε := ε) (η := η) p hist ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mu2; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨hp.1.le, hp.2.le⟩
  · exact ⟨le_rfl, zero_le_one⟩

end Beliefs2

end

end ReputationExit.CSAux



namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux

noncomputable section

variable {δ ε η : ℝ}

/-! ## Stackelberg values -/

lemma lowerStackelberg_eq (h : Params δ ε η) : (E δ ε η).lowerStackelberg 1 = K δ η := by
  unfold Env.lowerStackelberg
  apply le_antisymm
  · refine csSup_le ⟨_, fight δ ε η, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [lowerResp_acc]; exact h.V0_lt_K.le
    · rw [lowerResp_fight h.hη]
  · refine le_csSup ⟨K δ η, ?_⟩ ⟨fight δ ε η, lowerResp_fight h.hη⟩
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [lowerResp_acc]; exact h.V0_lt_K.le
    · rw [lowerResp_fight h.hη]

lemma upperStackelberg_eq (h : Params δ ε η) : (E δ ε η).upperStackelberg 1 = K δ η := by
  unfold Env.upperStackelberg
  apply le_antisymm
  · refine csSup_le ⟨_, fight δ ε η, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [upperResp_acc]; exact h.V0_lt_K.le
    · rw [upperResp_fight h.hη]
  · refine le_csSup ⟨K δ η, ?_⟩ ⟨fight δ ε η, upperResp_fight h.hη⟩
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [upperResp_acc]; exact h.V0_lt_K.le
    · rw [upperResp_fight h.hη]

lemma upperStatic_eq : (E δ ε η).upperStatic 1 = V0 ε := upperResp_acc

lemma epsK_lt (h : Params δ ε η) (hbar : epsilonBar δ η < ε) : ε * K δ η < V0 ε := by
  have hK := h.K_pos
  have he := h.eps_lt_one
  unfold epsilonBar at hbar
  have h1 : 2 / K δ η > 1 - ε := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hK] at h1
  unfold V0; rw [lt_div_iff₀ (by linarith)]
  nlinarith [h.hε]

lemma not_weakIC (h : Params δ ε η) (hbar : epsilonBar δ η < ε) :
    ¬ (E δ ε η).WeakIC 1 (fight δ ε η) := by
  intro hw
  have hr : prof .in_ ∈ (E δ ε η).resp ((E δ ε η).binary 0 (fight δ ε η)) := by
    apply nash_in; rw [gF_binary_fight]; simp [clip01]
  have := hw 0 ⟨le_rfl, zero_le_one⟩ _ hr
  rw [upperStatic_eq, lowerStackelberg_eq h] at this
  have e1 : (E δ ε η).pay (prof .in_) (E δ ε η).zero = 2 * ε := pay_in_acc
  have e2 : (E δ ε η).surv (prof .in_) (E δ ε η).zero = ε := surv_in _
  rw [e1, e2, pay_in_fight, surv_in] at this
  have := epsK_lt h hbar
  have := V0_fix h
  linarith

/-! ## Clause (2): a Markov equilibrium with payoff `V0` -/

section Clause2

variable (p : ℝ)

def S2 (hist : (E δ ε η).History) : Prop := Revealed hist ∨ hist = []

open Classical in
def act2 (hist : (E δ ε η).History) : (E δ ε η).C :=
  if S2 hist then acc δ ε η else if K δ η < astar ε η then acc δ ε η else fight δ ε η

open Classical in
def sig2 : (E δ ε η).Strategy where
  long hist := PMF.pure (act2 hist)
  short hist := if S2 hist then prof .in_ else prof .out

open Classical in
def V2 (hist : (E δ ε η).History) : ℝ := if S2 hist then V0 ε else max (K δ η) (astar ε η)

variable {p}

lemma act2_nil : act2 ([] : (E δ ε η).History) = acc δ ε η := by
  simp [act2, S2]

lemma S2_acc (hist : (E δ ε η).History) : S2 (hist ++ [((), acc δ ε η)]) :=
  Or.inl ((revealed_append _ _).2 (Or.inr rfl))

lemma S2_fight {hist : (E δ ε η).History} (hr : ¬ Revealed hist) :
    ¬ S2 (hist ++ [((), fight δ ε η)]) := by
  rintro (h' | h')
  · rw [revealed_append] at h'
    rcases h' with h' | h'
    · exact hr h'
    · exact acc_ne_fight h'.symm
  · simp at h'

lemma V2_le (h : Params δ ε η) (hist : (E δ ε η).History) :
    V2 (δ := δ) (ε := ε) (η := η) hist ≤ max (K δ η) (astar ε η) := by
  unfold V2; split_ifs
  · exact h.V0_lt_K.le.trans (le_max_left _ _)
  · exact le_rfl

lemma V2_nonneg (h : Params δ ε η) (hist : (E δ ε η).History) :
    0 ≤ V2 (δ := δ) (ε := ε) (η := η) hist := by
  unfold V2; split_ifs
  · exact h.V0_nonneg
  · exact (h.K_pos.le).trans (le_max_left _ _)

lemma astar_le (h : Params δ ε η) : astar ε η ≤ 2 + V0 ε := by
  have := h.V0_nonneg; have := h.hη; unfold astar; nlinarith

lemma eps_max (h : Params δ ε η) (hbar : epsilonBar δ η < ε) :
    ε * max (K δ η) (astar ε η) ≤ V0 ε := by
  rcases max_cases (K δ η) (astar ε η) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact (epsK_lt h hbar).le
  · have := astar_le h; have := V0_fix h; have := h.hε; nlinarith

lemma eta_K (h : Params δ ε η) : (1 - η) * (2 - δ) = η * K δ η := by
  have := K_rec h; linarith

lemma X2_le (h : Params δ ε η) (hbar : epsilonBar δ η < ε) (hist : (E δ ε η).History)
    (c : (E δ ε η).C) :
    (E δ ε η).pay ((sig2 (δ := δ) (ε := ε) (η := η)).short hist) c +
      (E δ ε η).surv (sig2.short hist) c * V2 (hist ++ [((), c)]) ≤ V2 hist := by
  by_cases hs : S2 hist
  · simp only [sig2, hs, if_true]
    have e : V2 (δ := δ) (ε := ε) (η := η) hist = V0 ε := by simp [V2, hs]
    rw [e, surv_in]
    rcases C_cases c with rfl | rfl
    · have : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), acc δ ε η)]) = V0 ε := by
        simp [V2, S2_acc]
      rw [pay_in_acc, this]; linarith [V0_fix h]
    · rw [pay_in_fight]
      have := V2_le h (hist ++ [((), fight δ ε η)])
      have := eps_max h hbar
      have := h.hε
      nlinarith
  · simp only [sig2, hs, if_false]
    have e : V2 (δ := δ) (ε := ε) (η := η) hist = max (K δ η) (astar ε η) := by simp [V2, hs]
    have hr : ¬ Revealed hist := fun h' => hs (Or.inl h')
    rw [e]
    rcases C_cases c with rfl | rfl
    · have : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), acc δ ε η)]) = V0 ε := by
        simp [V2, S2_acc]
      rw [pay_out_acc, surv_out_acc, this]
      have : 2 * (1 - η / 2) + (1 - η / 2) * V0 ε = astar ε η := by unfold astar; ring
      rw [this]; exact le_max_right _ _
    · have : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), fight δ ε η)]) =
          max (K δ η) (astar ε η) := by simp [V2, S2_fight hr]
      rw [pay_out_fight, surv_out_fight, this, eta_K h]
      have := le_max_left (K δ η) (astar ε η)
      have := h.hη; have := h.hη3
      nlinarith

lemma X2_choice (h : Params δ ε η) (hist : (E δ ε η).History) :
    ∃ c, (sig2 (δ := δ) (ε := ε) (η := η)).long hist = PMF.pure c ∧
      V2 hist ≤ (E δ ε η).pay (sig2.short hist) c +
        (E δ ε η).surv (sig2.short hist) c * V2 (hist ++ [((), c)]) := by
  refine ⟨act2 hist, rfl, ?_⟩
  by_cases hs : S2 hist
  · have ha : act2 (δ := δ) (ε := ε) (η := η) hist = acc δ ε η := by simp [act2, hs]
    simp only [sig2, hs, if_true]
    rw [ha]
    have e1 : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), acc δ ε η)]) = V0 ε := by
      simp [V2, S2_acc]
    have e2 : V2 (δ := δ) (ε := ε) (η := η) hist = V0 ε := by simp [V2, hs]
    rw [e1, e2, pay_in_acc, surv_in]; linarith [V0_fix h]
  · have hr : ¬ Revealed hist := fun h' => hs (Or.inl h')
    simp only [sig2, hs, if_false]
    have e2 : V2 (δ := δ) (ε := ε) (η := η) hist = max (K δ η) (astar ε η) := by simp [V2, hs]
    rw [e2]
    by_cases hk : K δ η < astar ε η
    · have ha : act2 (δ := δ) (ε := ε) (η := η) hist = acc δ ε η := by simp [act2, hs, hk]
      rw [ha]
      have e1 : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), acc δ ε η)]) = V0 ε := by
        simp [V2, S2_acc]
      rw [e1, pay_out_acc, surv_out_acc, max_eq_right hk.le]
      unfold astar; linarith
    · have ha : act2 (δ := δ) (ε := ε) (η := η) hist = fight δ ε η := by simp [act2, hs, hk]
      rw [ha]
      have e1 : V2 (δ := δ) (ε := ε) (η := η) (hist ++ [((), fight δ ε η)]) =
          max (K δ η) (astar ε η) := by simp [V2, S2_fight hr]
      push Not at hk
      rw [e1, pay_out_fight, surv_out_fight, max_eq_left hk, K_rec h]

lemma verify2 (h : Params δ ε η) (hbar : epsilonBar δ η < ε) :
    (∀ g τ, (E δ ε η).contValue 1 τ (sig2 (δ := δ) (ε := ε) (η := η)).short g ≤
      (E δ ε η).contValue 1 sig2.long sig2.short g) ∧
    (∀ g, (E δ ε η).contValue 1 (sig2 (δ := δ) (ε := ε) (η := η)).long sig2.short g = V2 g) :=
  verify h (sig2 (δ := δ) (ε := ε) (η := η)) V2 (max (K δ η) (astar ε η))
    ((h.K_pos.le).trans (le_max_left _ _))
    (fun g => by rw [abs_of_nonneg (V2_nonneg h g)]; exact V2_le h g)
    (X2_le h hbar) (X2_choice h)

lemma pay2 (h : Params δ ε η) (hbar : epsilonBar δ η < ε) :
    (E δ ε η).eqPayoff 1 (sig2 (δ := δ) (ε := ε) (η := η)) = V0 ε := by
  unfold Env.eqPayoff; rw [(verify2 h hbar).2]; simp [V2, S2]

lemma mu2_S2 (hist : (E δ ε η).History) (hs : S2 hist) :
    mu2 (δ := δ) (ε := ε) (η := η) p hist = 1 ∨ mu2 (δ := δ) (ε := ε) (η := η) p hist = p := by
  unfold mu2; split_ifs <;> simp_all [S2]

lemma mu2_notS2 (hist : (E δ ε η).History) (hs : ¬ S2 hist) :
    mu2 (δ := δ) (ε := ε) (η := η) p hist = 0 := by
  unfold S2 at hs; push Not at hs; simp [mu2, hs.1, hs.2]

lemma nash2 (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (hist : (E δ ε η).History) :
    (sig2 (δ := δ) (ε := ε) (η := η)).short hist ∈
      (E δ ε η).resp (mixBelief (mu2 p hist) (sig2.long hist) (fight δ ε η)) := by
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  obtain ⟨m0, m1⟩ := mu2_range (δ := δ) (ε := ε) (η := η) hp' hist
  by_cases hs : S2 hist
  · have ha : act2 (δ := δ) (ε := ε) (η := η) hist = acc δ ε η := by simp [act2, hs]
    simp only [sig2, hs, if_true, ha]
    apply nash_in
    rw [gF_mix _ m0 m1, gF_pure_acc]
    rcases mu2_S2 hist hs with e | e <;> rw [e]
    · norm_num
    · linarith [hp.1]
  · simp only [sig2, hs, if_false]
    apply nash_out
    rw [gF_mix _ m0 m1, mu2_notS2 hist hs]
    norm_num

lemma mpe2 (h : Params δ ε η) (hbar : epsilonBar δ η < ε) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (E δ ε η).IsMarkovPerfect (fight δ ε η) 1 p sig2 (mu2 p) := by
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  refine ⟨⟨fun hist => mu2_range hp' hist, (verify2 h hbar).1, nash2 hp,
    bayes2 act2 act2_nil sig2 (fun _ => rfl), consistent2 act2 act2_nil sig2 (fun _ => rfl) hp'⟩,
    ?_⟩
  intro g g' hm
  have key : ∀ g g' : (E δ ε η).History, mu2 p g = mu2 p g' → S2 g → S2 g' := by
    intro g g' hm hs
    by_contra hs'
    rw [mu2_notS2 g' hs'] at hm
    rcases mu2_S2 g hs with e | e <;> rw [e] at hm
    · norm_num at hm
    · linarith [hp.1]
  by_cases hs : S2 g
  · have hs' := key g g' hm hs
    simp [sig2, act2, hs, hs']
  · have hs' : ¬ S2 g' := fun hs' => hs (key g' g hm.symm hs')
    simp [sig2, act2, hs, hs']

end Clause2

end

end ReputationExit.CSAux



namespace ReputationExit.CICAux

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux ReputationExit.CSAux

variable {δ ε η : ℝ}

/-- The IC inequality at a reply with entry probability `x`, in closed form. -/
lemma ic_lhs (h : Params δ ε η) (r : MixedProfile A) :
    (E δ ε η).pay r (E δ ε η).zero + 1 * ((E δ ε η).surv r (E δ ε η).zero * (E δ ε η).upperStatic 1) =
      xIn r * V0 ε + (1 - xIn r) * astar ε η := by
  have e1 : (E δ ε η).pay r (E δ ε η).zero = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) :=
    pay_acc r
  have e2 : (E δ ε η).surv r (E δ ε η).zero = xIn r * ε + (1 - xIn r) * (1 - η / 2) := surv_acc r
  rw [e1, e2, upperStatic_eq]
  have hf := V0_fix h
  unfold astar
  linear_combination xIn r * hf

lemma ic_rhs (h : Params δ ε η) (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) + 1 * ((E δ ε η).surv r (fight δ ε η) * (E δ ε η).lowerStackelberg 1) =
      xIn r * (ε * K δ η) + (1 - xIn r) * K δ η := by
  rw [pay_fight, surv_fight, lowerStackelberg_eq h]
  have hk := K_rec h
  linear_combination (1 - xIn r) * hk

lemma in_iff (h : Params δ ε η) : (V0 ε < ε * K δ η ↔ ε < epsilonBar δ η) ∧
    (V0 ε ≤ ε * K δ η ↔ ε ≤ epsilonBar δ η) := by
  have hK := h.K_pos
  have he := h.eps_lt_one
  have hε := h.hε
  have hne : (1 - ε) ≠ 0 := by linarith
  have hKne : K δ η ≠ 0 := hK.ne'
  have e : ε * K δ η - V0 ε = ε * K δ η / (1 - ε) * (epsilonBar δ η - ε) := by
    unfold V0 epsilonBar; field_simp; ring
  have hc : 0 < ε * K δ η / (1 - ε) := by apply div_pos (mul_pos hε hK); linarith
  constructor
  · constructor
    · intro hlt
      have : 0 < ε * K δ η / (1 - ε) * (epsilonBar δ η - ε) := by rw [← e]; linarith
      have := (pos_iff_pos_of_mul_pos this).1 hc; linarith
    · intro hlt
      have : 0 < ε * K δ η / (1 - ε) * (epsilonBar δ η - ε) := mul_pos hc (by linarith)
      linarith
  · constructor
    · intro hle
      by_contra hc'
      push Not at hc'
      have : ε * K δ η / (1 - ε) * (epsilonBar δ η - ε) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
      linarith
    · intro hle
      have : 0 ≤ ε * K δ η / (1 - ε) * (epsilonBar δ η - ε) := mul_nonneg hc.le (by linarith)
      linarith

lemma out_strict (h : Params δ ε η) (hbar : ε ≤ epsilonBar δ η) : astar ε η < K δ η := by
  have hK := h.K_pos
  have he := h.eps_lt_one
  have h2 : 2 + V0 ε ≤ K δ η := by
    rw [two_V0 h, div_le_iff₀ (by linarith)]
    unfold epsilonBar at hbar
    have : 2 / K δ η ≤ 1 - ε := by linarith
    rw [div_le_iff₀ hK] at this; linarith
  have h0 : 0 ≤ 2 + V0 ε := by linarith [h.V0_nonneg]
  have hη := h.hη
  have hη1 : 0 ≤ 1 - η / 2 := by linarith [h.hη3]
  have h3 : (1 - η / 2) * (2 + V0 ε) ≤ (1 - η / 2) * K δ η := mul_le_mul_of_nonneg_left h2 hη1
  have h4 : 0 < η / 2 * K δ η := by positivity
  unfold astar; linarith

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η) :
    ((game δ ε η).toEnv.StrictIC 1 (fight δ ε η) ↔ ε < epsilonBar δ η) ∧
    ((game δ ε η).toEnv.WeakIC 1 (fight δ ε η) ↔ ε ≤ epsilonBar δ η) := by
  have h : Params δ ε η := ⟨hδ.1, hδ.2, hε, hη, hη3, hεs⟩
  have hr0 : prof .in_ ∈ (E δ ε η).resp ((E δ ε η).binary 0 (fight δ ε η)) := by
    apply nash_in; rw [gF_binary_fight]; simp [clip01]
  have hb0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨fun hic => ?_, fun hbar => ?_⟩, ⟨fun hic => ?_, fun hbar => ?_⟩⟩
  · have := hic 0 hb0 _ hr0
    rw [ic_lhs h, ic_rhs h, xIn_prof_in] at this
    exact (in_iff h).1.1 (by linarith)
  · intro β _ r _
    show (E δ ε η).pay r (E δ ε η).zero + 1 * ((E δ ε η).surv r (E δ ε η).zero * (E δ ε η).upperStatic 1) <
      (E δ ε η).pay r (fight δ ε η) + 1 * ((E δ ε η).surv r (fight δ ε η) * (E δ ε η).lowerStackelberg 1)
    rw [ic_lhs h, ic_rhs h]
    have h1 := (in_iff h).1.2 hbar
    have h2 := out_strict h hbar.le
    have hx0 := xIn_nonneg r
    have hx1 := xIn_le_one r
    rcases eq_or_lt_of_le hx1 with hx | hx
    · rw [hx]; linarith
    · have : (1 - xIn r) * astar ε η < (1 - xIn r) * K δ η :=
        mul_lt_mul_of_pos_left h2 (by linarith)
      have : xIn r * V0 ε ≤ xIn r * (ε * K δ η) := mul_le_mul_of_nonneg_left h1.le hx0
      linarith
  · have := hic 0 hb0 _ hr0
    rw [ic_lhs h, ic_rhs h, xIn_prof_in] at this
    exact (in_iff h).2.1 (by linarith)
  · intro β _ r _
    show (E δ ε η).pay r (E δ ε η).zero + 1 * ((E δ ε η).surv r (E δ ε η).zero * (E δ ε η).upperStatic 1) ≤
      (E δ ε η).pay r (fight δ ε η) + 1 * ((E δ ε η).surv r (fight δ ε η) * (E δ ε η).lowerStackelberg 1)
    rw [ic_lhs h, ic_rhs h]
    have h1 := (in_iff h).2.2 hbar
    have h2 := out_strict h hbar
    have hx0 := xIn_nonneg r
    have hx1 := xIn_le_one r
    have : (1 - xIn r) * astar ε η ≤ (1 - xIn r) * K δ η :=
      mul_le_mul_of_nonneg_left h2.le (by linarith)
    have : xIn r * V0 ε ≤ xIn r * (ε * K δ η) := mul_le_mul_of_nonneg_left h1 hx0
    linarith

end ReputationExit.CICAux



namespace ReputationExit.CSAAux

open MeasureTheory Set ReputationExit ReputationExit.ChainStore

variable {δ ε η : ℝ}

instance instFiniteC : Finite ((game δ ε η).C) := by
  show Finite (({0, 1} : Set ℝ))
  exact Set.toFinite _ |>.to_subtype

instance instDiscC : DiscreteTopology ((game δ ε η).C) := inferInstance

lemma memC (c : ℝ) : c ∈ (game δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _
  simp

lemma inc0 : incumbentOf 0 = .accommodate := by unfold incumbentOf; norm_num
lemma inc1 : incumbentOf 1 = .fight := by unfold incumbentOf; norm_num

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).Standing ∧ (game δ ε η).Assumption1 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hη0, hη1⟩ := hη
  refine ⟨⟨⟨(Set.toFinite _).countable, fun i => continuous_of_discreteTopology,
    ⟨1, ?_⟩, continuous_of_discreteTopology, ⟨2, ?_⟩, ?_, ?_, ?_⟩, ?_,
    ⟨min (1 - ε) (η / 2), ?_⟩⟩, ?_⟩
  · intro i a c _
    show |entrantPayoff (a 0) (incumbentOf c)| ≤ 1
    cases a 0 <;> cases incumbentOf c <;> simp [entrantPayoff]
  · intro a c _
    show |incumbentPayoff δ (a 0) (incumbentOf c)| ≤ 2
    cases a 0 <;> cases incumbentOf c <;> simp [incumbentPayoff] <;>
      rw [abs_le] <;> constructor <;> linarith
  · intro a c _
    show 0 ≤ incumbentPayoff δ (a 0) (incumbentOf c)
    cases a 0 <;> cases incumbentOf c <;> simp [incumbentPayoff] <;> linarith
  · intro a c _ y
    show (0 : ℝ) ≤ 1
    norm_num
  · intro c _ y
    exact measurable_const
  · intro a c _
    show ∑ _y : Unit, (1 : ℝ) = 1
    simp
  · refine ⟨lt_min (by linarith) (by linarith), continuous_of_discreteTopology, ?_⟩
    intro a c _
    show 0 < survival ε η (a 0) (incumbentOf c) ∧
      survival ε η (a 0) (incumbentOf c) ≤ 1 - min (1 - ε) (η / 2)
    have h1 := min_le_left (1 - ε) (η / 2)
    have h2 := min_le_right (1 - ε) (η / 2)
    cases a 0 <;> cases incumbentOf c <;> simp only [survival] <;>
      refine ⟨by linarith, by linarith⟩
  · intro a m hm
    constructor
    · ext c
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hmax⟩
        rcases (memC c).1 hc with h | h
        · exact h
        · exfalso
          have := hmax 0 ((memC 0).2 (Or.inl rfl))
          rw [h] at this
          show False
          change survival ε η (a 0) (incumbentOf 0) * (incumbentPayoff δ (a 0) (incumbentOf 0) + m) ≤
            survival ε η (a 0) (incumbentOf 1) * (incumbentPayoff δ (a 0) (incumbentOf 1) + m) at this
          rw [inc0, inc1] at this
          generalize a 0 = b at this
          cases b <;> simp only [survival, incumbentPayoff] at this <;> nlinarith
      · rintro rfl
        refine ⟨(memC 0).2 (Or.inl rfl), fun d hd => ?_⟩
        rcases (memC d).1 hd with h | h
        · rw [h]
        · rw [h]
          change survival ε η (a 0) (incumbentOf 1) * (incumbentPayoff δ (a 0) (incumbentOf 1) + m) ≤
            survival ε η (a 0) (incumbentOf 0) * (incumbentPayoff δ (a 0) (incumbentOf 0) + m)
          rw [inc0, inc1]
          cases a 0 <;> simp only [survival, incumbentPayoff] <;> nlinarith
    · ext c
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hmax⟩
        rcases (memC c).1 hc with h | h
        · exact h
        · exfalso
          have := hmax 0 ((memC 0).2 (Or.inl rfl))
          rw [h] at this
          change incumbentPayoff δ (a 0) (incumbentOf 0) ≤ incumbentPayoff δ (a 0) (incumbentOf 1) at this
          rw [inc0, inc1] at this
          generalize a 0 = b at this
          cases b <;> simp only [incumbentPayoff] at this <;> linarith
      · rintro rfl
        refine ⟨(memC 0).2 (Or.inl rfl), fun d hd => ?_⟩
        rcases (memC d).1 hd with h | h
        · rw [h]
        · rw [h]
          change incumbentPayoff δ (a 0) (incumbentOf 1) ≤ incumbentPayoff δ (a 0) (incumbentOf 0)
          rw [inc0, inc1]
          cases a 0 <;> simp only [incumbentPayoff] <;> linarith

end ReputationExit.CSAAux



namespace ReputationExit.CMBAux

open MeasureTheory Filter Topology ReputationExit ReputationExit.ChainStore ReputationExit.CSAux

instance instNonemptyEA : Nonempty EntrantAction := ⟨.in_⟩

lemma mix_pure {C : Set ℝ} (m : ℝ) (c : C) : mixBelief m (PMF.pure c) c = PMF.pure c := by
  unfold mixBelief
  simp only [ite_self]
  exact PMF.bind_const _ _

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η) ∧
          ((σ.short h 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
            {EntrantAction.in_} = 0) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith [hδ.2]
  have hgap : ε * (2 + K δ η) < K δ η := by
    unfold epsilonBar at hεb
    have h1 : ε * (2 + K δ η) < (1 - 2 / K δ η) * (2 + K δ η) :=
      mul_lt_mul_of_pos_right hεb (by linarith)
    have h2 : (1 - 2 / K δ η) * (2 + K δ η) = K δ η - 4 / K δ η := by
      field_simp; ring
    have h3 : 0 < 4 / K δ η := by positivity
    linarith
  have hεs : ε < epsilonS δ η := by
    unfold epsilonS
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h : Params δ ε η := ⟨hδ.1, hδ.2, hε, hη, hη3, hεs⟩
  obtain ⟨hSt, hA1⟩ := CSAAux.main δ ε η hδ ⟨hε, h.eps_lt_one⟩ ⟨hη, by linarith⟩
  have hcstar : (game δ ε η).toEnv.IsLowerStackelbergAction 1 (fight δ ε η) := by
    intro e
    rcases C_cases e with rfl | rfl
    · rw [lowerResp_acc, lowerResp_fight hη]; exact h.V0_lt_K.le
    · exact le_rfl
  have hic : (game δ ε η).toEnv.StrictIC 1 (fight δ ε η) :=
    ((CICAux.main δ ε η hδ hε hη hη3 hεs).1).2 hεb
  obtain ⟨hne, hbeh, hlow⟩ := theorem_1_forward (game δ ε η) hSt hA1 (fight δ ε η) hcstar hic p hp
  refine ⟨hne, fun σ μ hM hist hpos => ?_, by rw [hlow, lowerStackelberg_eq h]⟩
  have hL := hbeh σ μ hM hist hpos
  refine ⟨hL, ?_⟩
  have hS := hM.1.2.2.1 hist
  rw [hL, mix_pure] at hS
  have hx : xIn (σ.short hist) = 0 := (nash_fight_iff _).1 hS
  unfold xIn at hx
  rcases (ENNReal.toReal_eq_zero_iff _).1 hx with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top _ _)

end ReputationExit.CMBAux


open ReputationExit ReputationExit.ChainStore MeasureTheory in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η) ∧
          ((σ.short h 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
            {EntrantAction.in_} = 0) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η :=
  ReputationExit.CMBAux.main δ ε η hδ hε hη hη3 hεb p hp
