-- Prove2me | solution 1 for ReputationExit.chain_store_fixed_patience_regimes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:41:34.805812+00:00
-- url     : https://prove2.me/submissions/e242100d-52f2-43c5-bf5e-a072537664eb

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
import Theorems.hex_71.hex_01.Thm_ReputationExit_theorem_1_forward_discounted
import Theorems.hex_60.hex_1f.Thm_ReputationExit_theorem_1_converse_separating_discounted
import Theorems.hex_36.hex_b3.Thm_ReputationExit_theorem_1_converse_markov_payoffs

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



namespace ReputationExit.RV

open Filter Topology ReputationExit.ValueAux

noncomputable section

variable {R : Type*} (E : Env R Unit) (cs : E.C)

/-! ## Small helpers -/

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

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma coin_true' (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := rfl
lemma coin_false' (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := rfl

lemma mixTwo_left' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd, coin_true', coin_false', clip_eq β h0 h1]

lemma mixTwo_right' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd.symm, coin_true', coin_false', clip_eq β h0 h1]

/-! ## Revealed histories -/

/-- A history is revealed if it contains an action other than `cs`. -/
def Rev (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cs

variable {E cs}

lemma rev_append (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (h : E.History)
    (c : E.C) : Rev E cs (h ++ [((), c)]) ↔ Rev E cs h ∨ c = E.zero := by
  unfold Rev
  constructor
  · rintro ⟨x, hx, hne⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, hne⟩
    · rw [List.mem_singleton] at hx; subst hx
      right; rcases hC c with h' | h'
      · exact h'
      · exact absurd h' hne
  · rintro (⟨x, hx, hne⟩ | rfl)
    · exact ⟨x, List.mem_append_left _ hx, hne⟩
    · exact ⟨((), E.zero), by simp, hz⟩

lemma not_rev_nil : ¬ Rev E cs [] := by simp [Rev]

lemma get_cs {h : E.History} (hh : ¬ Rev E cs h) (s : Fin h.length) : (h.get s).2 = cs := by
  by_contra hne; exact hh ⟨h.get s, List.get_mem _ _, hne⟩

/-! ## Trembles -/

variable (E cs)

/-- The tremble: `0` with probability `1 - ε_n`, `cs` with probability `ε_n`. -/
def tr (n : ℕ) : E.History → PMF E.C := fun _ => mixTwo (1 - eps n) E.zero cs

variable {E cs}

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_val (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : (tr E cs n h c).toReal = if c = E.zero then 1 - eps n else eps n := by
  unfold tr
  rcases hC c with rfl | rfl
  · rw [mixTwo_left' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · rw [mixTwo_right' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (by linarith [b1 n]),
      if_neg (Ne.symm hz)]
    ring

lemma tr_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : 0 < tr E cs n h c := by
  have : 0 < (tr E cs n h c).toReal := by
    rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact (ENNReal.toReal_pos_iff.mp this).1

lemma tr_le_one (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) (c : E.C) : (tr E cs n h c).toReal ≤ 1 := by
  rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma lik_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) : 0 < E.actionLik (tr E cs n) h := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ =>
    ENNReal.toReal_pos (tr_pos hz hC n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_committed_rev {h : E.History} (hr : Rev E cs h) :
    E.actionLik (Env.committed cs) h = 0 := by
  obtain ⟨x, hx, hne⟩ := hr
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs]
  rw [PMF.pure_apply, if_neg hne]; simp

lemma lik_committed_clean {h : E.History} (hr : ¬ Rev E cs h) :
    E.actionLik (Env.committed cs) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_cs hr s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tr_small (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    {h : E.History} (hr : ¬ Rev E cs h) (hne : h ≠ []) :
    E.actionLik (tr E cs n) h ≤ eps n := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin h.length))]
  have hf : (tr E cs n (h.take (⟨0, hpos⟩ : Fin h.length)) (h.get ⟨0, hpos⟩).2).toReal
      = eps n := by
    rw [tr_val hz hC, get_cs hr, if_neg (Ne.symm hz)]
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin h.length),
      (tr E cs n (h.take s) (h.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one hz hC n _ _)
  nlinarith [eps_pos n]

lemma lik_pure_zero_clean (hz : E.zero ≠ cs) {h : E.History} (hr : ¬ Rev E cs h)
    (hne : h ≠ []) : E.actionLik (fun _ => PMF.pure E.zero) h = 0 := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  simp only [get_cs hr]
  rw [PMF.pure_apply, if_neg (Ne.symm hz)]; simp

/-! ## Beliefs -/

variable (E cs)

open Classical in
/-- Beliefs of the revealing profile: `1` after a revealing action, `p` at the root, `0` after
a nonempty record of `cs`. -/
def mu (p : ℝ) (h : E.History) : ℝ := if Rev E cs h then 1 else if h = [] then p else 0

variable {E cs}

lemma histProb_eq (hsig : ∀ r c y, E.sig r c y = 1) (τ : E.History → PMF E.C)
    (σS : E.History → R) (h : E.History) : E.histProb τ σS h = E.actionLik τ h := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [hsig]

lemma consistent (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) :
    E.IsConsistent cs p σ (mu E cs p) := by
  refine ⟨tr E cs, fun n g c => tr_pos hz hC n g c, fun g c => ?_, fun g => ?_⟩
  · rw [hσ]
    simp_rw [tr_val hz hC]
    by_cases hc : c = E.zero
    · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
    · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
      exact eps_tendsto
  · by_cases hr : Rev E cs g
    · have : ∀ n, E.actionPosterior p (tr E cs n) cs g = 1 := fun n => by
        unfold Env.actionPosterior
        rw [lik_committed_rev hr, mul_zero, add_zero]
        exact div_self (mul_pos hp.1 (lik_pos hz hC n g)).ne'
      simp only [this, mu, hr, if_true]; exact tendsto_const_nhds
    · have hpost : ∀ n, E.actionPosterior p (tr E cs n) cs g =
          p * E.actionLik (tr E cs n) g / (p * E.actionLik (tr E cs n) g + (1 - p)) := fun n => by
        unfold Env.actionPosterior; rw [lik_committed_clean hr, mul_one]
      simp only [hpost]
      by_cases hne : g = []
      · subst hne
        simp only [mu, hr, if_false, if_true]
        simp [Env.actionLik]
      · simp only [mu, hr, hne, if_false]
        have h1p : 0 < 1 - p := by linarith [hp.2]
        apply squeeze_zero (fun n => ?_) (fun n => ?_)
          ((eps_tendsto.const_mul (p / (1 - p))).trans (by simp))
        · have := lik_pos hz hC n g; have := hp.1; positivity
        · have h1 := lik_pos hz hC n g
          have h2 := lik_tr_small hz hC n hr hne
          rw [div_le_iff₀ (by have := hp.1; positivity)]
          have : p * E.actionLik (tr E cs n) g ≤ p * eps n :=
            mul_le_mul_of_nonneg_left h2 hp.1.le
          have h3 : 0 ≤ p / (1 - p) * eps n * (p * E.actionLik (tr E cs n) g) := by
            have := hp.1; have := eps_pos n; positivity
          have h4 : p / (1 - p) * eps n * (1 - p) = p * eps n := by field_simp
          nlinarith

lemma bayes_ok (hz : E.zero ≠ cs) (hsig : ∀ r c y, E.sig r c y = 1) {p : ℝ}
    (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) (g : E.History)
    (hpos : 0 < E.uncondProb p σ cs g) : mu E cs p g = E.bayes p σ cs g := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq hsig] at hpos ⊢
  have hl : σ.long = fun _ => PMF.pure E.zero := funext hσ
  by_cases hr : Rev E cs g
  · rw [lik_committed_rev hr] at hpos ⊢
    simp only [mul_zero, add_zero] at hpos ⊢
    rw [div_self hpos.ne']; simp [mu, hr]
  · rw [lik_committed_clean hr]
    by_cases hne : g = []
    · subst hne; simp [mu, hr, Env.actionLik]
    · rw [hl, lik_pure_zero_clean hz hr hne]; simp [mu, hr, hne]

/-! ## Verification of the long-run player's optimality -/

lemma verify (hss : ∀ r c y, E.survSig r c y = E.surv r c) {q B : ℝ} (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (σ : E.Strategy) (V : E.History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, E.contValue 1 τ σ.short g ≤ E.contValue 1 σ.long σ.short g) ∧
      (∀ g, E.contValue 1 σ.long σ.short g = V g) := by
  have hX : ∀ g c, E.pay (σ.short g) c + 1 * ∑ y, E.survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := fun g c => by
    simp [hss]
  have hup : ∀ τ g, E.contValue 1 τ σ.short g ≤ V g := fun τ g =>
    cont_le_V E hb hdq τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs E hb _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ E.contValue 1 σ.long σ.short g := fun g =>
    V_le_cont E hb hdq σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  exact ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## The revealing Markov perfect equilibrium -/

variable (E cs)

open Classical in
/-- The revealing profile: the rational type always plays `0`; short-run play depends only on
the belief. -/
def revStrat (p : ℝ) (r1 rp r0 : R) : E.Strategy where
  long _ := PMF.pure E.zero
  short h := if mu E cs p h = 1 then r1 else if mu E cs p h = p then rp else r0

variable {E cs}

theorem reveal_mpe (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rp r0 : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs))
    (hpr : rp ∈ E.resp (mixBelief p (PMF.pure E.zero) cs))
    (h0 : r0 ∈ E.resp (mixBelief 0 (PMF.pure E.zero) cs))
    (V1 Vr V0 : ℝ)
    (hV1 : V1 = E.pay r1 E.zero + E.surv r1 E.zero * V1)
    (hV1c : E.pay r1 cs + E.surv r1 cs * V1 ≤ V1)
    (hVr : Vr = E.pay rp E.zero + E.surv rp E.zero * V1)
    (hVrc : E.pay rp cs + E.surv rp cs * V0 ≤ Vr)
    (hV0 : V0 = E.pay r0 E.zero + E.surv r0 E.zero * V1)
    (hV0c : E.pay r0 cs + E.surv r0 cs * V0 ≤ V0) :
    E.IsMarkovPerfect cs 1 p (revStrat E cs p r1 rp r0) (mu E cs p) ∧
      E.eqPayoff 1 (revStrat E cs p r1 rp r0) = Vr := by
  classical
  set σ := revStrat E cs p r1 rp r0 with hσdef
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  have hp0 : (0 : ℝ) ≠ p := ne_of_lt hp.1
  -- the three classes of histories
  have hshort : ∀ g, σ.short g = if Rev E cs g then r1 else if g = [] then rp else r0 := by
    intro g
    show (if mu E cs p g = 1 then r1 else if mu E cs p g = p then rp else r0) = _
    by_cases hr : Rev E cs g
    · have : mu E cs p g = 1 := by simp [mu, hr]
      rw [this, if_pos rfl, if_pos hr]
    · by_cases hne : g = []
      · have : mu E cs p g = p := by subst hne; simp [mu, not_rev_nil]
        rw [this, if_neg hp1, if_pos rfl, if_neg hr, if_pos hne]
      · have : mu E cs p g = 0 := by simp [mu, hr, hne]
        rw [this, if_neg zero_ne_one, if_neg hp0, if_neg hr, if_neg hne]
  let V : E.History → ℝ := fun g => if Rev E cs g then V1 else if g = [] then Vr else V0
  have hVz : ∀ g, V (g ++ [((), E.zero)]) = V1 := fun g => by
    simp only [V, (rev_append hz hC g E.zero).2 (Or.inr rfl), if_true]
  have hVc : ∀ g, V (g ++ [((), cs)]) = if Rev E cs g then V1 else V0 := fun g => by
    have hiff := rev_append hz hC g cs
    by_cases hr : Rev E cs g
    · simp only [V, hiff.2 (Or.inl hr), hr, if_true]
    · have : ¬ Rev E cs (g ++ [((), cs)]) := fun h => by
        rcases hiff.1 h with h | h
        · exact hr h
        · exact hz h.symm
      simp only [V, this, hr, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
  have hM : 0 ≤ |V1| + |Vr| + |V0| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vr| + |V0| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vr, abs_nonneg V0]
  have hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g]
    rcases hC c with hc | hc <;> rw [hc]
    · rw [hVz]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
    · rw [hVc]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨E.zero, rfl, ?_⟩
    rw [hshort g, hVz]
    by_cases hr : Rev E cs g
    · simp only [V, hr, if_true]; linarith
    · by_cases hne : g = []
      · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
      · simp only [V, hr, hne, if_false]; linarith
  obtain ⟨hopt, hval⟩ := verify hss hb hdq σ V _ hM hVb hle hch
  have hmu : ∀ g, mu E cs p g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    unfold mu; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hresp : ∀ g, σ.short g ∈ E.resp (mixBelief (mu E cs p g) (σ.long g) cs) := by
    intro g
    have hl : σ.long g = PMF.pure E.zero := rfl
    rw [hl, hshort g]
    by_cases hr : Rev E cs g
    · simp only [mu, hr, if_true]; exact h1
    · by_cases hne : g = []
      · subst hne; simp only [mu, not_rev_nil, if_false, if_true]; exact hpr
      · simp only [mu, hr, hne, if_false]; exact h0
  refine ⟨⟨⟨hmu, hopt, hresp, fun g hg => bayes_ok hz hsig σ (fun _ => rfl) g hg,
    consistent hz hC hp σ (fun _ => rfl)⟩, fun g g' hgg => ⟨rfl, ?_⟩⟩, ?_⟩
  · simp only [σ, revStrat, hgg]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.RV



namespace ReputationExit.TX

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

theorem monotone (hη : 0 < η) (hδ1 : δ < 1) (heps : ε < 1 - η) : (G δ ε η).Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show (E δ ε η).surv β c < (E δ ε η).surv α c
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · have : ε < 1 - η / 2 := by linarith
      rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · simp [G, game, inc_acc, incumbentPayoff]; linarith
    · simp [G, game, inc_fight, incumbentPayoff]
      all_goals nlinarith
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


lemma mixBelief_apply {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin_true, coin_false]

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma gF_mix (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF (E δ ε η).C) :
    gF (mixBelief μ τ (fight δ ε η)) = μ * gF τ + (1 - μ) := by
  unfold gF
  rw [mixBelief_apply, clip_eq μ h0 h1]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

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

end

end ReputationExit.TX



namespace ReputationExit.CSXAux

open MeasureTheory Filter Topology ReputationExit ReputationExit.ChainStore ReputationExit.TX

variable {δ ε η : ℝ}

lemma coe_acc : ((acc δ ε η : (E δ ε η).C) : ℝ) = 0 := rfl
lemma coe_fight : ((fight δ ε η : (E δ ε η).C) : ℝ) = 1 := rfl

lemma lr_fight (d : ℝ) :
    (E δ ε η).lowerResp d (fight δ ε η) = (1 - η) * (2 - δ) / (1 - d * (1 - η)) :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => by
      unfold Env.repeatedValue
      rw [pay_fight, surv_fight, (nash_fight_iff r).1 hr]
      simp)

lemma lr_acc (d : ℝ) :
    (E δ ε η).lowerResp d (acc δ ε η) = 2 * ε / (1 - d * ε) :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => by
      unfold Env.repeatedValue
      rw [pay_acc, surv_acc, (nash_acc_iff r).1 hr]
      simp)

lemma fight_mem_iff (d : ℝ) :
    (1 : ℝ) ∈ (E δ ε η).stackelbergSet d ↔
      2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by
  constructor
  · rintro ⟨c, hc, hc1⟩
    have hcf : c = fight δ ε η := Subtype.ext hc1
    subst hcf
    have := hc (acc δ ε η)
    rwa [lr_acc, lr_fight] at this
  · intro h
    refine ⟨fight δ ε η, fun e => ?_, rfl⟩
    rcases C_cases e with rfl | rfl
    · rw [lr_acc, lr_fight]; exact h
    · exact le_rfl

lemma acc_mem_iff (d : ℝ) :
    (0 : ℝ) ∈ (E δ ε η).stackelbergSet d ↔
      (1 - η) * (2 - δ) / (1 - d * (1 - η)) ≤ 2 * ε / (1 - d * ε) := by
  constructor
  · rintro ⟨c, hc, hc1⟩
    have hca : c = acc δ ε η := Subtype.ext hc1
    subst hca
    have := hc (fight δ ε η)
    rwa [lr_acc, lr_fight] at this
  · intro h
    refine ⟨acc δ ε η, fun e => ?_, rfl⟩
    rcases C_cases e with rfl | rfl
    · exact le_rfl
    · rw [lr_acc, lr_fight]; exact h

lemma set_sub (d : ℝ) : (E δ ε η).stackelbergSet d ⊆ {0, 1} := by
  rintro x ⟨c, -, rfl⟩
  rcases C_cases c with rfl | rfl
  · left; rfl
  · right; rfl

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (∀ d ∈ Set.Ioo (0 : ℝ) 1,
      ((1 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
      ((0 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) ≤ 2 * ε / (1 - d * ε))) ∧
    ∃ dbar ∈ Set.Ioo (0 : ℝ) 1, ∀ d ∈ Set.Ico dbar 1,
      (game δ ε η).toEnv.stackelbergSet d = {1} := by
  refine ⟨fun d _ => ⟨fight_mem_iff d, acc_mem_iff d⟩, ?_⟩
  obtain ⟨hε0, hεs⟩ := hε
  set P : ℝ := (1 - η) * (2 - δ) with hP
  have hKη : η * K δ η = P := by
    rw [hP]; unfold K; field_simp
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith [hδ.2]
  -- `ε < ε_s` is `2εη < P(1-ε)`
  have hkey : 2 * ε * η < P * (1 - ε) := by
    unfold epsilonS at hεs
    rw [lt_div_iff₀ (by linarith)] at hεs
    nlinarith
  -- the linear gap `g(d) = 2ε(1 - d(1-η)) - P(1 - dε)`
  set g1 : ℝ := 2 * ε * η - P * (1 - ε) with hg1
  have hg1neg : g1 < 0 := by rw [hg1]; linarith
  set m : ℝ := |2 * ε * (1 - η) - P * ε| + 1 with hm
  have hmpos : 0 < m := by positivity
  set dbar : ℝ := max (1 / 2) (1 + g1 / m) with hdbar
  have hdbar1 : dbar < 1 := by
    rw [hdbar]
    apply max_lt (by norm_num)
    have : g1 / m < 0 := div_neg_of_neg_of_pos hg1neg hmpos
    linarith
  refine ⟨dbar, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), hdbar1⟩, fun d hd => ?_⟩
  have hd0 : 1 / 2 ≤ d := le_trans (le_max_left _ _) hd.1
  have hd1 : d < 1 := hd.2
  have hdg : 1 + g1 / m ≤ d := le_trans (le_max_right _ _) hd.1
  have hεη : ε < 1 - η := by
    have : epsilonS δ η < 1 - η := by
      unfold epsilonS
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [hδ.1]
    linarith
  have hA : 0 < 1 - d * ε := by nlinarith
  have hF : 0 < 1 - d * (1 - η) := by nlinarith
  -- strict preference for fighting
  have hgap : 2 * ε * (1 - d * (1 - η)) < P * (1 - d * ε) := by
    have e : 2 * ε * (1 - d * (1 - η)) - P * (1 - d * ε) =
        g1 + (1 - d) * (2 * ε * (1 - η) - P * ε) := by rw [hg1]; ring
    have h1 : (1 - d) * (2 * ε * (1 - η) - P * ε) < (1 - d) * m := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      rw [hm]; linarith [le_abs_self (2 * ε * (1 - η) - P * ε)]
    have h2 : (1 - d) * m ≤ -g1 := by
      have : g1 / m * m = g1 := div_mul_cancel₀ g1 hmpos.ne'
      nlinarith
    linarith
  have hlt : 2 * ε / (1 - d * ε) < P / (1 - d * (1 - η)) := by
    rw [div_lt_div_iff₀ hA hF]; linarith
  apply Set.Subset.antisymm
  · intro x hx
    rcases set_sub (δ := δ) (ε := ε) (η := η) d hx with rfl | rfl
    · have := (acc_mem_iff (δ := δ) (ε := ε) (η := η) d).1 hx
      rw [← hP] at this
      linarith
    · rfl
  · rintro x rfl
    exact (fight_mem_iff d).2 (by rw [← hP]; exact hlt.le)

end ReputationExit.CSXAux



namespace ReputationExit.CSVAux

open MeasureTheory Filter Topology ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux

variable {δ ε η : ℝ}

lemma stack_eq (d : ℝ) :
    (game δ ε η).toEnv.lowerStackelberg d =
      max ((1 - η) * (2 - δ) / (1 - d * (1 - η))) (2 * ε / (1 - d * ε)) := by
  have hr : Set.range ((E δ ε η).lowerResp d) =
      {(1 - η) * (2 - δ) / (1 - d * (1 - η)), 2 * ε / (1 - d * ε)} := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      rcases C_cases c with rfl | rfl
      · right; rw [lr_acc]; rfl
      · left; rw [lr_fight]
    · rintro (rfl | rfl)
      · exact ⟨fight δ ε η, lr_fight d⟩
      · exact ⟨acc δ ε η, lr_acc d⟩
  show sSup (Set.range ((E δ ε η).lowerResp d)) = _
  rw [hr, csSup_pair]

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (∀ d : ℝ, (game δ ε η).toEnv.lowerStackelberg d =
      max ((1 - η) * (2 - δ) / (1 - d * (1 - η))) (2 * ε / (1 - d * ε))) ∧
    (game δ ε η).toEnv.lowerStackelberg 1 = K δ η ∧
    Tendsto (fun d => (game δ ε η).toEnv.lowerStackelberg d) (𝓝[<] 1) (𝓝 (K δ η)) := by
  obtain ⟨hε0, hεs⟩ := hε
  have hKη : η * K δ η = (1 - η) * (2 - δ) := by
    unfold K; field_simp
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith [hδ.2]
  have hε1 : ε < 1 := by
    have : epsilonS δ η < 1 := by
      unfold epsilonS; rw [div_lt_one (by linarith)]; linarith
    linarith
  -- at `d = 1` fighting wins: `2ε/(1-ε) < K`
  have hkey : 2 * ε / (1 - ε) < K δ η := by
    unfold epsilonS at hεs
    rw [lt_div_iff₀ (by linarith)] at hεs
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hval1 : max ((1 - η) * (2 - δ) / (1 - 1 * (1 - η))) (2 * ε / (1 - 1 * ε)) = K δ η := by
    have e1 : (1 - η) * (2 - δ) / (1 - 1 * (1 - η)) = K δ η := by
      have : (1 : ℝ) - 1 * (1 - η) = η := by ring
      rw [this]; rfl
    have e2 : 2 * ε / (1 - 1 * ε) = 2 * ε / (1 - ε) := by ring_nf
    rw [e1, e2]
    exact max_eq_left hkey.le
  refine ⟨stack_eq, by rw [stack_eq]; exact hval1, ?_⟩
  have hc1 : ContinuousAt (fun d : ℝ => (1 - η) * (2 - δ) / (1 - d * (1 - η))) 1 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    norm_num; linarith
  have hc2 : ContinuousAt (fun d : ℝ => 2 * ε / (1 - d * ε)) 1 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    norm_num; linarith
  have ht := hc1.tendsto.max hc2.tendsto
  rw [hval1] at ht
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  refine ht'.congr' (Eventually.of_forall fun d => ?_)
  exact (stack_eq d).symm

end ReputationExit.CSVAux



namespace ReputationExit.CAIAux

open MeasureTheory Filter Topology ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux

variable {δ ε η : ℝ}

noncomputable def V0d (ε d : ℝ) : ℝ := 2 * ε / (1 - d * ε)
noncomputable def PFd (δ η d : ℝ) : ℝ := (1 - η) * (2 - δ) / (1 - d * (1 - η))

lemma ur_acc (d : ℝ) : (E δ ε η).upperResp d (acc δ ε η) = V0d ε d :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => by
      unfold Env.repeatedValue V0d
      rw [pay_acc, surv_acc, (nash_acc_iff r).1 hr]
      simp)

lemma ic_lhs (d : ℝ) (hd : d * ε ≠ 1) (r : MixedProfile A) :
    (E δ ε η).pay r (E δ ε η).zero + d * ((E δ ε η).surv r (E δ ε η).zero * (E δ ε η).upperStatic d) =
      xIn r * V0d ε d + (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) := by
  have e1 : (E δ ε η).pay r (E δ ε η).zero = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) :=
    pay_acc r
  have e2 : (E δ ε η).surv r (E δ ε η).zero = xIn r * ε + (1 - xIn r) * (1 - η / 2) := surv_acc r
  have e3 : (E δ ε η).upperStatic d = V0d ε d := ur_acc d
  rw [e1, e2, e3]
  have hfix : 2 * ε + d * (ε * V0d ε d) = V0d ε d := by
    have : (1 - d * ε) ≠ 0 := fun h => hd (by linarith)
    have hV : V0d ε d * (1 - d * ε) = 2 * ε := by unfold V0d; exact div_mul_cancel₀ _ this
    linear_combination (-1 : ℝ) * hV
  linear_combination xIn r * hfix

lemma ic_rhs (d : ℝ) (hd : d * (1 - η) ≠ 1) (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) + d * ((E δ ε η).surv r (fight δ ε η) * PFd δ η d) =
      xIn r * (d * ε * PFd δ η d) + (1 - xIn r) * PFd δ η d := by
  rw [pay_fight, surv_fight]
  have hfix : (1 - η) * (2 - δ) + d * ((1 - η) * PFd δ η d) = PFd δ η d := by
    have : (1 - d * (1 - η)) ≠ 0 := fun h => hd (by linarith)
    have hP : PFd δ η d * (1 - d * (1 - η)) = (1 - η) * (2 - δ) := by
      unfold PFd; exact div_mul_cancel₀ _ this
    linear_combination (-1 : ℝ) * hP
  linear_combination (1 - xIn r) * hfix

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (ε < epsilonBar δ η → (game δ ε η).toEnv.AsymptoticStrictIC (fun _ => fight δ ε η)) ∧
    (epsilonBar δ η < ε → ¬ (game δ ε η).toEnv.AsymptoticWeakIC (fun _ => fight δ ε η)) := by
  obtain ⟨hε0, hεs⟩ := hε
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith [hδ.2]
  have hε1 : ε < 1 := by
    have : epsilonS δ η < 1 := by
      unfold epsilonS; rw [div_lt_one (by linarith)]; linarith
    linarith
  have hη1 : 0 < 1 - η := by linarith
  -- values at d = 1
  have hPF1 : PFd δ η 1 = K δ η := by
    unfold PFd K; congr 1; ring
  have hV01 : V0d ε 1 = 2 * ε / (1 - ε) := by unfold V0d; ring_nf
  have hV0K : V0d ε 1 < PFd δ η 1 := by
    rw [hPF1, hV01]
    unfold epsilonS at hεs
    rw [lt_div_iff₀ (by linarith)] at hεs
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  -- continuity at d = 1
  have cV0 : ContinuousAt (fun d => V0d ε d) 1 := by
    unfold V0d
    apply ContinuousAt.div continuousAt_const (by fun_prop); norm_num; linarith
  have cPF : ContinuousAt (fun d => PFd δ η d) 1 := by
    unfold PFd
    apply ContinuousAt.div continuousAt_const (by fun_prop); norm_num; linarith
  have hmaxev : ∀ᶠ d in 𝓝 (1 : ℝ), V0d ε d < PFd δ η d := cV0.eventually_lt cPF hV0K
  have hev01 : ∀ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  -- the value of the Stackelberg payoff near 1
  have hstack : ∀ d, V0d ε d < PFd δ η d →
      (E δ ε η).lowerStackelberg d = PFd δ η d := by
    intro d hd
    rw [show (E δ ε η).lowerStackelberg d = (game δ ε η).toEnv.lowerStackelberg d from rfl,
      ReputationExit.CSVAux.stack_eq]
    exact max_eq_left (le_of_lt (by unfold V0d PFd at hd; exact hd))
  constructor
  · intro hbar
    -- In: V0 < ε K ; Out: (1-η/2)(2+V0) < K
    have hin1 : V0d ε 1 < 1 * ε * PFd δ η 1 := by
      rw [hPF1, hV01, one_mul]
      unfold epsilonBar at hbar
      have : 2 / K δ η < 1 - ε := by linarith
      rw [div_lt_iff₀ hKpos] at this
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hout1 : (1 - η / 2) * (2 + 1 * V0d ε 1) < PFd δ η 1 := by
      rw [hPF1, hV01, one_mul]
      have h2 : 2 + 2 * ε / (1 - ε) ≤ K δ η := by
        have hne1 : (1 - ε) ≠ 0 := by linarith
        have e : 2 + 2 * ε / (1 - ε) = 2 / (1 - ε) := by field_simp; ring
        rw [e, div_le_iff₀ (by linarith)]
        unfold epsilonBar at hbar
        have : 2 / K δ η < 1 - ε := by linarith
        rw [div_lt_iff₀ hKpos] at this; linarith
      have h0 : 0 ≤ 2 + 2 * ε / (1 - ε) := by
        have : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
        linarith
      have h3 : (1 - η / 2) * (2 + 2 * ε / (1 - ε)) ≤ (1 - η / 2) * K δ η :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : 0 < η / 2 * K δ η := by positivity
      linarith
    have cin : ContinuousAt (fun d => d * ε * PFd δ η d) 1 := by
      apply ContinuousAt.mul (by fun_prop) cPF
    have cout : ContinuousAt (fun d => (1 - η / 2) * (2 + d * V0d ε d)) 1 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.add continuousAt_const
      exact ContinuousAt.mul continuousAt_id cV0
    have hinev : ∀ᶠ d in 𝓝 (1 : ℝ), V0d ε d < d * ε * PFd δ η d := cV0.eventually_lt cin hin1
    have houtev : ∀ᶠ d in 𝓝 (1 : ℝ), (1 - η / 2) * (2 + d * V0d ε d) < PFd δ η d :=
      cout.eventually_lt cPF hout1
    have hall : ∀ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Set.Ioo (0 : ℝ) 1 ∧ V0d ε d < PFd δ η d ∧
        V0d ε d < d * ε * PFd δ η d ∧ (1 - η / 2) * (2 + d * V0d ε d) < PFd δ η d := by
      filter_upwards [hev01, nhdsWithin_le_nhds hmaxev, nhdsWithin_le_nhds hinev,
        nhdsWithin_le_nhds houtev] with d h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hall
    refine ⟨l, hl, fun d hd _ => ?_⟩
    obtain ⟨hd01, hmax, hin, hout⟩ := hsub hd
    have hdε : d * ε ≠ 1 := by nlinarith [hd01.1, hd01.2]
    have hdη : d * (1 - η) ≠ 1 := by nlinarith [hd01.1, hd01.2]
    intro β _ r _
    show (E δ ε η).pay r (E δ ε η).zero + d * ((E δ ε η).surv r (E δ ε η).zero * (E δ ε η).upperStatic d) <
      (E δ ε η).pay r (fight δ ε η) + d * ((E δ ε η).surv r (fight δ ε η) * (E δ ε η).lowerStackelberg d)
    rw [hstack d hmax, ic_lhs d hdε, ic_rhs d hdη]
    have hx0 := xIn_nonneg r
    have hx1 := xIn_le_one r
    rcases eq_or_lt_of_le hx1 with hx | hx
    · rw [hx]; linarith
    · have : (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) < (1 - xIn r) * PFd δ η d :=
        mul_lt_mul_of_pos_left hout (by linarith)
      have : xIn r * V0d ε d ≤ xIn r * (d * ε * PFd δ η d) := mul_le_mul_of_nonneg_left hin.le hx0
      linarith
  · intro hbar hw
    obtain ⟨l, hl, hic⟩ := hw
    have hin1 : 1 * ε * PFd δ η 1 < V0d ε 1 := by
      rw [hPF1, hV01, one_mul]
      unfold epsilonBar at hbar
      have : 1 - ε < 2 / K δ η := by linarith
      rw [lt_div_iff₀ hKpos] at this
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    have cin : ContinuousAt (fun d => d * ε * PFd δ η d) 1 := by
      apply ContinuousAt.mul (by fun_prop) cPF
    have hinev : ∀ᶠ d in 𝓝 (1 : ℝ), d * ε * PFd δ η d < V0d ε d := cin.eventually_lt cV0 hin1
    have hl' : ∀ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Set.Ioo l 1 := Ioo_mem_nhdsLT hl
    have hall2 : ∀ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Set.Ioo (0 : ℝ) 1 ∧ d ∈ Set.Ioo l 1 ∧
        V0d ε d < PFd δ η d ∧ d * ε * PFd δ η d < V0d ε d := by
      filter_upwards [hev01, hl', nhdsWithin_le_nhds hmaxev, nhdsWithin_le_nhds hinev]
        with d a b c e
      exact ⟨a, b, c, e⟩
    obtain ⟨d, hd01, hdl, hmax, hin⟩ := hall2.exists
    have hdε : d * ε ≠ 1 := by nlinarith [hd01.1, hd01.2]
    have hdη : d * (1 - η) ≠ 1 := by nlinarith [hd01.1, hd01.2]
    have hr0 : prof .in_ ∈ (E δ ε η).resp ((E δ ε η).binary 0 (fight δ ε η)) := by
      rw [mem_nash]
      have hg : gF ((E δ ε η).binary 0 (fight δ ε η)) = 0 := by
        unfold gF Env.binary mixTwo
        rw [PMF.map_apply]
        simp [coin]
        rw [if_neg (fun h => acc_ne_fight h.symm)]
        simp [clip01]
      refine ⟨fun _ => xIn_prof_in, fun h => by rw [hg] at h; norm_num at h⟩
    have := hic d hdl hd01.1 0 ⟨le_rfl, zero_le_one⟩ _ hr0
    have this' : (E δ ε η).pay (prof .in_) (E δ ε η).zero +
        d * ((E δ ε η).surv (prof .in_) (E δ ε η).zero * (E δ ε η).upperStatic d) ≤
        (E δ ε η).pay (prof .in_) (fight δ ε η) +
          d * ((E δ ε η).surv (prof .in_) (fight δ ε η) * (E δ ε η).lowerStackelberg d) := this
    rw [hstack d hmax, ic_lhs d hdε, ic_rhs d hdη, xIn_prof_in] at this'
    linarith

end ReputationExit.CAIAux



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



namespace ReputationExit.CFFAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux ReputationExit.CAIAux

instance instNonemptyEA : Nonempty EntrantAction := ⟨.in_⟩

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) ↔
      (2 * ε / (1 - d * ε) < d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
        (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
          (1 - η) * (2 - δ) / (1 - d * (1 - η)))) ∧
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η)) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η))) := by
  have hdε1 : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hdη1 : d * (1 - η) < 1 := by nlinarith [hd.1, hd.2]
  have hdε : d * ε ≠ 1 := ne_of_lt hdε1
  have hdη : d * (1 - η) ≠ 1 := ne_of_lt hdη1
  have hls : (game δ ε η).toEnv.lowerStackelberg d = PFd δ η d := by
    rw [CSVAux.stack_eq d]; exact max_eq_left hstack
  have hcstar : (game δ ε η).toEnv.IsLowerStackelbergAction d (fight δ ε η) := by
    intro e
    rcases C_cases e with rfl | rfl
    · show (E δ ε η).lowerResp d (acc δ ε η) ≤ (E δ ε η).lowerResp d (fight δ ε η)
      rw [lr_acc, lr_fight]; exact hstack
    · exact le_rfl
  have hD : (1 - η / 2) * (2 + d * V0d ε d) = (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) := by
    unfold V0d; ring
  -- the IC inequality for a reply `r`, in terms of its entry probability
  have hic : ∀ r : MixedProfile (fun _ : Fin 1 => EntrantAction),
      ((game δ ε η).toEnv.pay r (game δ ε η).toEnv.zero +
          d * ((game δ ε η).toEnv.surv r (game δ ε η).toEnv.zero *
            (game δ ε η).toEnv.upperStatic d) <
        (game δ ε η).toEnv.pay r (fight δ ε η) +
          d * ((game δ ε η).toEnv.surv r (fight δ ε η) * (game δ ε η).toEnv.lowerStackelberg d)) ↔
      xIn r * V0d ε d + (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) <
        xIn r * (d * ε * PFd δ η d) + (1 - xIn r) * PFd δ η d := by
    intro r
    rw [hls]
    show (E δ ε η).pay r (E δ ε η).zero + d * ((E δ ε η).surv r (E δ ε η).zero *
        (E δ ε η).upperStatic d) < (E δ ε η).pay r (fight δ ε η) +
          d * ((E δ ε η).surv r (fight δ ε η) * PFd δ η d) ↔ _
    rw [ic_lhs d hdε, ic_rhs d hdη]
  have hiff : (game δ ε η).toEnv.StrictIC d (fight δ ε η) ↔
      (V0d ε d < d * ε * PFd δ η d ∧ (1 - η / 2) * (2 + d * V0d ε d) < PFd δ η d) := by
    constructor
    · intro h
      have hin := (hic (prof .in_)).1 (h 0 ⟨le_rfl, zero_le_one⟩ (prof .in_) (by
        rw [mem_nash, gF_binary_fight]
        refine ⟨fun _ => xIn_prof_in, fun h' => ?_⟩
        norm_num [clip01] at h'))
      have hout := (hic (prof .out)).1 (h 1 ⟨zero_le_one, le_rfl⟩ (prof .out) (by
        rw [mem_nash, gF_binary_fight]
        refine ⟨fun h' => ?_, fun _ => xIn_prof_out⟩
        norm_num [clip01] at h'))
      rw [xIn_prof_in] at hin
      rw [xIn_prof_out] at hout
      constructor <;> linarith
    · rintro ⟨hin, hout⟩ β _ r _
      rw [hic]
      have hx0 := xIn_nonneg r
      have hx1 := xIn_le_one r
      rcases eq_or_lt_of_le hx1 with hx | hx
      · rw [hx]; linarith
      · have : (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) < (1 - xIn r) * PFd δ η d :=
          mul_lt_mul_of_pos_left hout (by linarith)
        have : xIn r * V0d ε d ≤ xIn r * (d * ε * PFd δ η d) :=
          mul_le_mul_of_nonneg_left hin.le hx0
        linarith
  refine ⟨?_, fun hIC p hp => ?_⟩
  · rw [hiff, hD]; rfl
  · obtain ⟨hSt, hA1⟩ := CSAAux.main δ ε η hδ ⟨hε, hε1⟩ ⟨hη, by linarith⟩
    obtain ⟨h1, h2, h3⟩ := theorem_1_forward_discounted (game δ ε η) hSt hA1 d hd (fight δ ε η)
      hcstar hIC p hp
    exact ⟨h1, h2, by rw [h3, hls]; rfl⟩

end ReputationExit.CFFAux



namespace ReputationExit.CFIAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux ReputationExit.CAIAux

theorem main (δ ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    (game δ ε η).toEnv.WeakIC d (fight δ ε η) ↔
      (2 * ε / (1 - d * ε) ≤ d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
        (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) ≤
          (1 - η) * (2 - δ) / (1 - d * (1 - η))) := by
  have hdε1 : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hdη1 : d * (1 - η) < 1 := by nlinarith [hd.1, hd.2]
  have hdε : d * ε ≠ 1 := ne_of_lt hdε1
  have hdη : d * (1 - η) ≠ 1 := ne_of_lt hdη1
  have hls : (game δ ε η).toEnv.lowerStackelberg d = PFd δ η d := by
    rw [CSVAux.stack_eq d]; exact max_eq_left hstack
  have hD : (1 - η / 2) * (2 + d * V0d ε d) =
      (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) := by
    unfold V0d; ring
  have hic : ∀ r : MixedProfile (fun _ : Fin 1 => EntrantAction),
      ((game δ ε η).toEnv.pay r (game δ ε η).toEnv.zero +
          d * ((game δ ε η).toEnv.surv r (game δ ε η).toEnv.zero *
            (game δ ε η).toEnv.upperStatic d) ≤
        (game δ ε η).toEnv.pay r (fight δ ε η) +
          d * ((game δ ε η).toEnv.surv r (fight δ ε η) * (game δ ε η).toEnv.lowerStackelberg d)) ↔
      xIn r * V0d ε d + (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) ≤
        xIn r * (d * ε * PFd δ η d) + (1 - xIn r) * PFd δ η d := by
    intro r
    rw [hls]
    show (E δ ε η).pay r (E δ ε η).zero + d * ((E δ ε η).surv r (E δ ε η).zero *
        (E δ ε η).upperStatic d) ≤ (E δ ε η).pay r (fight δ ε η) +
          d * ((E δ ε η).surv r (fight δ ε η) * PFd δ η d) ↔ _
    rw [ic_lhs d hdε, ic_rhs d hdη]
  have hiff : (game δ ε η).toEnv.WeakIC d (fight δ ε η) ↔
      (V0d ε d ≤ d * ε * PFd δ η d ∧ (1 - η / 2) * (2 + d * V0d ε d) ≤ PFd δ η d) := by
    constructor
    · intro h
      have hin := (hic (prof .in_)).1 (h 0 ⟨le_rfl, zero_le_one⟩ (prof .in_) (by
        rw [mem_nash, gF_binary_fight]
        refine ⟨fun _ => xIn_prof_in, fun h' => ?_⟩
        norm_num [clip01] at h'))
      have hout := (hic (prof .out)).1 (h 1 ⟨zero_le_one, le_rfl⟩ (prof .out) (by
        rw [mem_nash, gF_binary_fight]
        refine ⟨fun h' => ?_, fun _ => xIn_prof_out⟩
        norm_num [clip01] at h'))
      rw [xIn_prof_in] at hin
      rw [xIn_prof_out] at hout
      constructor <;> linarith
    · rintro ⟨hin, hout⟩ β _ r _
      rw [hic]
      have hx0 := xIn_nonneg r
      have hx1 := xIn_le_one r
      have h1 : (1 - xIn r) * ((1 - η / 2) * (2 + d * V0d ε d)) ≤ (1 - xIn r) * PFd δ η d :=
        mul_le_mul_of_nonneg_left hout (by linarith)
      have h2 : xIn r * V0d ε d ≤ xIn r * (d * ε * PFd δ η d) :=
        mul_le_mul_of_nonneg_left hin hx0
      linarith
  rw [hiff, hD]; rfl

end ReputationExit.CFIAux



namespace ReputationExit.CFQAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) ↔
      ε < (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d) ∧
    ((game δ ε η).toEnv.WeakIC d (fight δ ε η) ↔
      ε ≤ (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d) := by
  have hd0 : 0 < d := hd.1
  have hdε1 : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hdη1 : d * (1 - η) < 1 := by nlinarith [hd.1, hd.2]
  set P := (1 - η) * (2 - δ) / (1 - d * (1 - η)) with hPdef
  have hPpos : 0 < P := by
    apply div_pos _ (by linarith); nlinarith [hδ.2]
  have hdP : 0 < d * P := mul_pos hd0 hPpos
  have hpos1 : 0 < 1 - d * ε := by linarith
  -- V0 < dεP ↔ ε < thr  (and the weak version)
  have hin_s : 2 * ε / (1 - d * ε) < d * ε * P ↔ ε < (1 - 2 / (d * P)) / d := by
    rw [div_lt_iff₀ hpos1, lt_div_iff₀ hd0]
    constructor
    · intro h
      -- 2 < d P (1 - d ε)
      have h1 : 2 < d * P * (1 - d * ε) := by nlinarith
      have h2 : 2 / (d * P) < 1 - d * ε := by rw [div_lt_iff₀ hdP]; linarith
      linarith
    · intro h
      have h2 : 2 / (d * P) < 1 - d * ε := by linarith
      rw [div_lt_iff₀ hdP] at h2
      nlinarith
  have hin_w : 2 * ε / (1 - d * ε) ≤ d * ε * P ↔ ε ≤ (1 - 2 / (d * P)) / d := by
    rw [div_le_iff₀ hpos1, le_div_iff₀ hd0]
    constructor
    · intro h
      have h1 : 2 ≤ d * P * (1 - d * ε) := by nlinarith
      have h2 : 2 / (d * P) ≤ 1 - d * ε := by rw [div_le_iff₀ hdP]; linarith
      linarith
    · intro h
      have h2 : 2 / (d * P) ≤ 1 - d * ε := by linarith
      rw [div_le_iff₀ hdP] at h2
      nlinarith
  -- the stay-out constraint is implied by the entry constraint
  have hout_of : 2 * ε / (1 - d * ε) ≤ d * ε * P →
      (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) < P := by
    intro h
    have h1 : 2 ≤ d * P * (1 - d * ε) := by
      have := (div_le_iff₀ hpos1).1 h; nlinarith
    have h3 : (2 - η) < P * (1 - d * ε) := by
      have : d * P * (1 - d * ε) ≤ P * (1 - d * ε) := by
        have := mul_le_mul_of_nonneg_right hd.2 (mul_pos hPpos hpos1).le
        nlinarith
      linarith
    have e : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) = (2 - η) / (1 - d * ε) := by
      field_simp; ring
    rw [e, div_lt_iff₀ hpos1]; exact h3
  have hS := (CFFAux.main δ ε η hδ hε hε1 hη hη3 d hd hstack).1
  have hW := CFIAux.main δ ε η hε hε1 hη d hd hstack
  refine ⟨hS.trans ⟨fun h => hin_s.1 h.1, fun h => ⟨hin_s.2 h, hout_of (hin_s.2 h).le⟩⟩,
    hW.trans ⟨fun h => hin_w.1 h.1, fun h => ⟨hin_w.2 h, (hout_of (hin_w.2 h)).le⟩⟩⟩

end ReputationExit.CFQAux



namespace ReputationExit.CFSAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux ReputationExit.CAIAux

instance instNonemptyEA : Nonempty EntrantAction := ⟨.in_⟩

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hhold : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) ≤
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hentry : d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) < 2 * ε / (1 - d * ε)) :
    ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p ≤
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) - e := by
  have hdε : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hdη : d * (1 - η) < 1 := by nlinarith [hd.1, hd.2]
  have hne : (1 : ℝ) - d * ε ≠ 0 := ne_of_gt (by linarith)
  have hneη : (1 : ℝ) - d * (1 - η) ≠ 0 := ne_of_gt (by linarith)
  set V := 2 * ε / (1 - d * ε) with hVdef
  set P := (1 - η) * (2 - δ) / (1 - d * (1 - η)) with hPdef
  have hfixV : 2 * ε + d * (ε * V) = V := by
    have hV : V * (1 - d * ε) = 2 * ε := div_mul_cancel₀ _ hne
    linear_combination (-1 : ℝ) * hV
  have hfixP : (1 - η) * (2 - δ) + d * ((1 - η) * P) = P := by
    have hP : P * (1 - d * (1 - η)) = (1 - η) * (2 - δ) := div_mul_cancel₀ _ hneη
    linear_combination (-1 : ℝ) * hP
  have hz : (game δ ε η).toEnv.zero = acc δ ε η := rfl
  have hus : (game δ ε η).toEnv.upperStatic d = V := ur_acc d
  have hls : (game δ ε η).toEnv.lowerStackelberg d = P := by
    rw [CSVAux.stack_eq d]; exact max_eq_left hgap.le
  have hcstar : (game δ ε η).toEnv.IsLowerStackelbergAction d (fight δ ε η) := by
    intro e
    rcases C_cases e with rfl | rfl
    · show (E δ ε η).lowerResp d (acc δ ε η) ≤ (E δ ε η).lowerResp d (fight δ ε η)
      rw [lr_acc, lr_fight]; exact hgap.le
    · exact le_rfl
  have hfail0 : ∀ r ∈ (game δ ε η).toEnv.resp (PMF.pure (game δ ε η).toEnv.zero),
      (game δ ε η).toEnv.pay r (fight δ ε η) +
          d * ((game δ ε η).toEnv.surv r (fight δ ε η) * (game δ ε η).toEnv.lowerStackelberg d) <
        (game δ ε η).toEnv.pay r (game δ ε η).toEnv.zero +
          d * ((game δ ε η).toEnv.surv r (game δ ε η).toEnv.zero *
            (game δ ε η).toEnv.upperStatic d) := by
    intro r hr
    rw [hz] at hr
    have hx : xIn r = 1 := (nash_acc_iff r).1 hr
    rw [hus, hls, hz, pay_fight, surv_fight, pay_acc, surv_acc, hx]
    have e1 : (1 : ℝ) * (2 * ε) + (1 - 1) * (2 * (1 - η / 2)) +
        d * ((1 * ε + (1 - 1) * (1 - η / 2)) * V) = V := by linear_combination hfixV
    have e2 : (1 - (1 : ℝ)) * ((1 - η) * (2 - δ)) + d * ((1 * ε + (1 - 1) * (1 - η)) * P) =
        d * ε * P := by ring
    rw [e1, e2]; exact hentry
  have hhold1 : ∀ r ∈ (game δ ε η).toEnv.resp (PMF.pure (fight δ ε η)),
      (game δ ε η).toEnv.pay r (game δ ε η).toEnv.zero +
          d * ((game δ ε η).toEnv.surv r (game δ ε η).toEnv.zero *
            (game δ ε η).toEnv.upperStatic d) ≤
        (game δ ε η).toEnv.pay r (fight δ ε η) +
          d * ((game δ ε η).toEnv.surv r (fight δ ε η) * (game δ ε η).toEnv.lowerStackelberg d) := by
    intro r hr
    have hx : xIn r = 0 := (nash_fight_iff r).1 hr
    rw [hus, hls, hz, pay_fight, surv_fight, pay_acc, surv_acc, hx]
    have e1 : (0 : ℝ) * (2 * ε) + (1 - 0) * (2 * (1 - η / 2)) +
        d * ((0 * ε + (1 - 0) * (1 - η / 2)) * V) = (2 - η) + d * (1 - η / 2) * V := by ring
    have e2 : (1 - (0 : ℝ)) * ((1 - η) * (2 - δ)) + d * ((0 * ε + (1 - 0) * (1 - η)) * P) = P := by
      linear_combination hfixP
    rw [e1, e2]; exact hhold
  obtain ⟨hSt, hA1⟩ := CSAAux.main δ ε η hδ ⟨hε, hε1⟩ ⟨hη, by linarith⟩
  have hgapG : (game δ ε η).toEnv.upperStatic d < (game δ ε η).toEnv.lowerStackelberg d := by
    rw [hus, hls]; exact hgap
  obtain ⟨e, he, hev⟩ := theorem_1_converse_separating_discounted (game δ ε η) hSt hA1 d hd
    (fight δ ε η) hcstar hfail0 hhold1 hgapG
  refine ⟨e, he, ?_⟩
  filter_upwards [hev] with p hp
  exact ⟨hp.1, by rw [← hls]; exact hp.2⟩

end ReputationExit.CFSAux



namespace ReputationExit.CMYAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX
  ReputationExit.CSXAux ReputationExit.CAIAux

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hfail : (1 - η) * (2 - δ) / (1 - d * (1 - η)) <
      (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε))) ∧
      (p < 1 / 2 → (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        {(2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε))}) := by
  have hdε : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hne : (1 : ℝ) - d * ε ≠ 0 := ne_of_gt (by linarith)
  set V := 2 * ε / (1 - d * ε) with hVdef
  set D := (2 - η) + d * (1 - η / 2) * V with hDdef
  have hfix : 2 * ε + d * (ε * V) = V := by
    have hV : V * (1 - d * ε) = 2 * ε := div_mul_cancel₀ _ hne
    linear_combination (-1 : ℝ) * hV
  have hz : (game δ ε η).toEnv.zero = acc δ ε η := rfl
  have hls : (game δ ε η).toEnv.lowerStatic d = V := lr_acc d
  have hus : (game δ ε η).toEnv.upperStatic d = V := ur_acc d
  have hfailC : ∀ a ∈ (game δ ε η).toEnv.resp (PMF.pure (fight δ ε η)),
      (game δ ε η).toEnv.repeatedValue d a (fight δ ε η) <
        (game δ ε η).toEnv.pay a (game δ ε η).toEnv.zero +
          d * ((game δ ε η).toEnv.surv a (game δ ε η).toEnv.zero *
            (game δ ε η).toEnv.lowerStatic d) := by
    intro a ha
    have hx : xIn a = 0 := (nash_fight_iff a).1 ha
    have hrv : (game δ ε η).toEnv.repeatedValue d a (fight δ ε η) =
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by
      show (E δ ε η).repeatedValue d a (fight δ ε η) = _
      unfold Env.repeatedValue
      rw [pay_fight, surv_fight, hx]; simp
    rw [hrv, hls, hz, pay_acc, surv_acc, hx]
    have e : (0 : ℝ) * (2 * ε) + (1 - 0) * (2 * (1 - η / 2)) +
        d * ((0 * ε + (1 - 0) * (1 - η / 2)) * V) = D := by
      rw [hDdef]; ring
    rw [e]; exact hfail
  obtain ⟨hSt, hA1⟩ := CSAAux.main δ ε η hδ ⟨hε, hε1⟩ ⟨hη, by linarith⟩
  have hform : ∀ v ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p,
      ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ (game δ ε η).toEnv.resp
        ((game δ ε η).toEnv.binary β (fight δ ε η)),
        v = D - xIn a * (D - V) := by
    rintro v ⟨σ, μ, hm, rfl⟩
    obtain ⟨β, hβ, a, ha, w, hw, hpay⟩ := theorem_1_converse_markov_payoffs (game δ ε η) hSt hA1 d
      hd (fight δ ε η) hfailC p hp σ μ hm
    rw [hls, hus] at hw
    have hwV : w = V := le_antisymm hw.2 hw.1
    refine ⟨β, hβ, a, ha, ?_⟩
    rw [hpay, hwV, hz, pay_acc, surv_acc, hDdef]
    linear_combination xIn a * hfix
  refine ⟨fun v hv => ?_, fun hp2 v hv => ?_⟩
  · obtain ⟨β, -, a, -, rfl⟩ := hform v hv
    have h0 := xIn_nonneg a
    have h1 := xIn_le_one a
    rw [Set.mem_uIcc]
    rcases le_total V D with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  · obtain ⟨β, hβ, a, ha, rfl⟩ := hform v hv
    have hx : xIn a = 0 := by
      rw [mem_nash, gF_binary_fight] at ha
      apply ha.2
      have h1 : clip01 β = β := by
        unfold clip01
        rw [min_eq_right hβ.2.le, max_eq_right (by linarith [hβ.1, hp.2])]
      rw [h1]; linarith [hβ.1]
    rw [hx]; simp

end ReputationExit.CMYAux



namespace ReputationExit.CFRAux

open MeasureTheory Filter Topology Set ReputationExit ReputationExit.ChainStore ReputationExit.TX

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d <
        (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d ∧
    (ε < (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
    ((1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d < ε →
      ε ≤ (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d →
      ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
        ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p ≤
          (1 - η) * (2 - δ) / (1 - d * (1 - η)) - e) ∧
    ((1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d < ε →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) / (1 - d * ε))) := by
  have hd0 : 0 < d := hd.1
  have hdε1 : d * ε < 1 := by nlinarith [hd.1, hd.2]
  have hdη1 : d * (1 - η) < 1 := by nlinarith [hd.1, hd.2]
  set P := (1 - η) * (2 - δ) / (1 - d * (1 - η)) with hPdef
  have hPpos : 0 < P := by
    apply div_pos _ (by linarith); nlinarith [hδ.2]
  have hdP : 0 < d * P := mul_pos hd0 hPpos
  have hpos1 : 0 < 1 - d * ε := by linarith
  have hD : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) = (2 - η) / (1 - d * ε) := by
    field_simp; ring
  -- entry constraint ↔ threshold
  have hin_s : 2 * ε / (1 - d * ε) < d * ε * P ↔ ε < (1 - 2 / (d * P)) / d := by
    rw [div_lt_iff₀ hpos1, lt_div_iff₀ hd0]
    constructor
    · intro h
      have h1 : 2 < d * P * (1 - d * ε) := by nlinarith
      have h2 : 2 / (d * P) < 1 - d * ε := by rw [div_lt_iff₀ hdP]; linarith
      linarith
    · intro h
      have h2 : 2 / (d * P) < 1 - d * ε := by linarith
      rw [div_lt_iff₀ hdP] at h2
      nlinarith
  have hfail_s : d * ε * P < 2 * ε / (1 - d * ε) ↔ (1 - 2 / (d * P)) / d < ε := by
    rw [lt_div_iff₀ hpos1, div_lt_iff₀ hd0]
    constructor
    · intro h
      have h1 : d * P * (1 - d * ε) < 2 := by nlinarith
      have h2 : 1 - d * ε < 2 / (d * P) := by rw [lt_div_iff₀ hdP]; linarith
      linarith
    · intro h
      have h2 : 1 - d * ε < 2 / (d * P) := by linarith
      rw [lt_div_iff₀ hdP] at h2
      nlinarith
  -- stay-out constraint ↔ second threshold
  have hout_w : (2 - η) / (1 - d * ε) ≤ P ↔ ε ≤ (1 - (2 - η) / P) / d := by
    rw [div_le_iff₀ hpos1, le_div_iff₀ hd0]
    constructor
    · intro h
      have : (2 - η) / P ≤ 1 - d * ε := by rw [div_le_iff₀ hPpos]; linarith
      linarith
    · intro h
      have h2 : (2 - η) / P ≤ 1 - d * ε := by linarith
      rw [div_le_iff₀ hPpos] at h2; linarith
  have hout_f : P < (2 - η) / (1 - d * ε) ↔ (1 - (2 - η) / P) / d < ε := by
    rw [lt_div_iff₀ hpos1, div_lt_iff₀ hd0]
    constructor
    · intro h
      have : 1 - d * ε < (2 - η) / P := by rw [lt_div_iff₀ hPpos]; linarith
      linarith
    · intro h
      have h2 : 1 - d * ε < (2 - η) / P := by linarith
      rw [lt_div_iff₀ hPpos] at h2; linarith
  refine ⟨?_, fun h p hp => ?_, fun h1 h2 => ?_, fun h p hp => ?_⟩
  · apply div_lt_div_of_pos_right _ hd0
    have : (2 - η) / P < 2 / (d * P) := by
      rw [div_lt_div_iff₀ hPpos hdP]
      have : d * P ≤ P := by nlinarith [hd.2]
      nlinarith
    linarith
  · have hIC := ((CFQAux.main δ ε η hδ hε hε1 hη hη3 d hd hgap.le).1).2 h
    exact ((CFFAux.main δ ε η hδ hε hε1 hη hη3 d hd hgap.le).2 hIC p hp).2.2
  · have hentry := hfail_s.2 h1
    have hhold : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) ≤ P := by
      rw [hD]; exact hout_w.2 h2
    exact CFSAux.main δ ε η hδ hε hε1 hη hη3 d hd hgap hhold hentry
  · have hfail : P < (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) := by
      rw [hD]; exact hout_f.2 h
    have := (CMYAux.main δ ε η hδ hε hε1 hη hη3 d hd hfail p hp).1
    rw [hD] at this
    exact this

end ReputationExit.CFRAux


open ReputationExit ReputationExit.ChainStore Filter Topology in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d <
        (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d ∧
    (ε < (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
    ((1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d < ε →
      ε ≤ (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d →
      ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
        ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p ≤
          (1 - η) * (2 - δ) / (1 - d * (1 - η)) - e) ∧
    ((1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d < ε →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) / (1 - d * ε))) :=
  ReputationExit.CFRAux.main δ ε η hδ hε hε1 hη hη3 d hd hgap
