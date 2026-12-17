-- Prove2me | solution 1 for DownstreamSwap.uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:36.402204+00:00
-- url     : https://prove2.me/submissions/0fc45c46-e245-4401-a916-0873f7b297e3

import Theorems.hex_8d.hex_d9.Thm_DownstreamSwap_lemma_1
import Theorems.hex_d1.hex_8e.Thm_DownstreamSwap_lemma_6
import Theorems.hex_36.hex_c8.Thm_DownstreamSwap_grid_net
import Theorems.hex_0d.hex_25.Thm_DownstreamSwap_partition_loss
import Theorems.hex_91.hex_30.Thm_DownstreamSwap_minimax_step
import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol
open DownstreamSwap Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev Hist (d t : ℕ) := Fin t → V d × V d
private noncomputable def mix {d : ℕ} (P : Finset (V d)) (p : P → ℝ) : Measure (V d) :=
  ∑ x : P, ENNReal.ofReal (p x) • Measure.dirac x.val

private lemma mix_prob {d : ℕ} {P : Finset (V d)} {p : P → ℝ} (hp : p ∈ stdSimplex ℝ P) :
    IsProbabilityMeasure (mix P p) := by
  constructor
  simp [mix, Measure.finsetSum_apply, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x)]
  exact hp.2

private lemma mix_support {d : ℕ} {P : Finset (V d)} (p : P → ℝ) :
    (mix P p) (P : Set _)ᶜ = 0 := by
  simp [mix, Measure.finsetSum_apply, Measure.dirac_apply' _ P.finite_toSet.measurableSet.compl]

private lemma mix_int {d : ℕ} {P : Finset (V d)} (p : P → ℝ) (f : V d → ℝ≥0∞) :
    ∫⁻ x, f x ∂(mix P p) = ∑ x : P, ENNReal.ofReal (p x) * f x.val := by
  simp [mix, lintegral_finsetSum_measure, lintegral_smul_measure]

private lemma law_prob {d : ℕ} {F A : Strategy d} (hf : ∀ t, IsMarkovKernel (F t))
    (ha : ∀ t, IsMarkovKernel (A t)) (t : ℕ) : IsProbabilityMeasure (law F A t) := by
  induction t with
  | zero => unfold law; infer_instance
  | succ t ih =>
    haveI := hf t
    haveI := ha t
    exact Measure.isProbabilityMeasure_map (measurable_append t).aemeasurable

private lemma law_support {d : ℕ} {F A : Strategy d} (P C : Set (V d))
    (hp : MeasurableSet P) (hc : MeasurableSet C)
    (hf : IsStrategyIn P F) (ha : IsStrategyIn C A) (t : ℕ) :
    ∀ᵐ h ∂law F A t, ∀ j, (h j).1 ∈ P ∧ (h j).2 ∈ C := by
  have hm (n) : MeasurableSet {h : Hist d n | ∀ j, (h j).1 ∈ P ∧ (h j).2 ∈ C} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (hp.preimage (measurable_fst.comp (measurable_pi_apply j))).inter (hc.preimage (measurable_snd.comp (measurable_pi_apply j)))
  induction t with
  | zero => simp
  | succ t ih =>
    haveI := (hf t).1
    haveI := (ha t).1
    haveI := law_prob (fun t => (hf t).1) (fun t => (ha t).1) t
    apply (ae_map_iff (measurable_append t).aemeasurable (hm _)).2
    have h1 := Measure.ae_compProd_of_ae_fst ((F t) ×ₖ (A t)) (hm t) ih
    have h2 : ∀ᵐ q ∂(law F A t ⊗ₘ ((F t) ×ₖ (A t))), q.2 ∈ P ×ˢ C := by
      apply Measure.ae_compProd_of_ae_ae ((hp.prod hc).preimage measurable_snd)
      apply Filter.Eventually.of_forall
      intro h
      rw [Kernel.prod_apply]
      exact Measure.ae_prod_iff_ae_ae (hp.prod hc) |>.2 (by
        filter_upwards [show ∀ᵐ x ∂F t h, x ∈ P from (hf t).2 h] with x hx
        filter_upwards [show ∀ᵐ y ∂A t h, y ∈ C from (ha t).2 h] with y hy
        exact ⟨hx,hy⟩)
    filter_upwards [h1,h2] with q hq hy
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hy
    · simpa using hq i

private lemma potential_integral {d : ℕ} {F A : Strategy d} {C : Set (V d)}
    (hf : ∀ t, IsMarkovKernel (F t)) (ha : IsStrategyIn C A)
    (Φ : (t : ℕ) → Hist d t → ℝ≥0∞) (hm : ∀ t, Measurable (Φ t))
    (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hstep : ∀ t h y, y ∈ C → (∫⁻ x, Φ (t+1) (Fin.snoc h (x,y)) ∂F t h) ≤ b * Φ t h)
    (T : ℕ) :
    (∫⁻ h, Φ T h ∂law F A T) ≤ b^T * Φ 0 (fun i => Fin.elim0 i) := by
  induction T with
  | zero => simp [law]
  | succ t ih =>
    haveI := hf t
    haveI := (ha t).1
    haveI := law_prob hf (fun t => (ha t).1) t
    have hmeas := (hm (t+1)).comp (measurable_append (β := V d × V d) t)
    rw [law, lintegral_map (hm _) (measurable_append _)]
    erw [Measure.lintegral_compProd (μ := law F A t) (κ := (F t) ×ₖ (A t)) hmeas]
    calc
      _ ≤ ∫⁻ h, b * Φ t h ∂law F A t := by
        apply lintegral_mono
        intro h
        change (∫⁻ q, Φ (t+1) (Fin.snoc h q) ∂((F t) ×ₖ (A t)) h) ≤ b * Φ t h
        erw [Kernel.prod_apply (F t) (A t) h, lintegral_prod_symm _ ((hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
        calc
          _ ≤ ∫⁻ _y, b * Φ t h ∂A t h := by
            apply lintegral_mono_ae
            filter_upwards [show ∀ᵐ y ∂A t h, y ∈ C from (ha t).2 h] with y hy
            exact hstep _ _ _ hy
          _ = _ := by haveI := (ha t).1; simp
      _ ≤ _ := by
        rw [lintegral_const_mul _ (hm t), pow_succ', mul_assoc]
        gcongr

private noncomputable def netLoss {d : ℕ} {P : Finset (V d)} {J : Type*}
    (i : J → P → Fin d) (s : J → P → Bool) (j : J) (q : V d × V d) : ℝ := by
  classical
  exact ∑ a : P, if q.1 = a.val then (if s j a then (1:ℝ) else -1) *
    (q.2 (i j a) - a.val (i j a)) else 0

private lemma netLoss_at {d : ℕ} {P : Finset (V d)} {J : Type*}
    (i : J → P → Fin d) (s : J → P → Bool) (j : J) (x : P) (y : V d) :
    netLoss i s j (x.val,y) = (if s j x then (1:ℝ) else -1) *
    (y (i j x) - x.val (i j x)) := by
  classical
  simp [netLoss, ← Subtype.ext_iff]

private lemma netLoss_meas {d : ℕ} {P : Finset (V d)} {J : Type*}
    (i : J → P → Fin d) (s : J → P → Bool) (j : J) : Measurable (netLoss i s j) := by
  classical
  unfold netLoss
  apply Finset.measurable_fun_sum
  intro x _
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) <;> fun_prop

private lemma adaptive_game {d T : ℕ} {C : Set (V d)} (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hC : C.Nonempty) (hcube : C ⊆ cube d) (P : Finset (V d)) (hn : IsLinftyNet C P (1/T))
    (ht : 0 < T) {J : Type*} [Fintype J] (i : J → P → Fin d) (s : J → P → Bool)
    (η prior : J → ℝ) (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1)
    (hprior : ∀ j, 0 < prior j) (hsum : ∑ j, prior j ≤ 1) :
    ∃ F : Strategy d, IsStrategyIn (P : Set _) F ∧ ∀ A, IsStrategyIn C A →
    ∀ δ : ℝ, 0 < δ → (law F A T) {h | ¬ ∀ j,
      (∑ t, netLoss i s j (h t)) ≤ 2 + T*η j + Real.log (1/(δ*prior j))/η j} ≤
      ENNReal.ofReal δ := by
  classical
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  let score (t : ℕ) (h : Hist d t) (j : J) : ℤ := ∑ a, ⌊T * netLoss i s j (h a)⌋
  let cost (j : J) := η j*(1/T)+(η j)^2
  let w (t : ℕ) (z : J → ℤ) (j : J) := prior j * Real.exp (η j*((z j : ℝ)/T) - t*cost j)
  let v (t : ℕ) (z : J → ℤ) (j : J) := w t z j * Real.exp (-cost j) * η j
  have wp (t z j) : 0 ≤ w t z j := mul_nonneg (hprior j).le (Real.exp_pos _).le
  have vp (t z j) : 0 ≤ v t z j := mul_nonneg (mul_nonneg (wp _ _ _) (Real.exp_pos _).le) (hη _).le
  choose p hp hstep using fun t (z : J → ℤ) => minimax_step hc hcomp hC P hn (v t z) (vp t z) i s
  have hm (t) : Measurable (score t) := by
    apply measurable_pi_lambda; intro j
    apply Finset.measurable_fun_sum; intro a _
    exact Int.measurable_floor.comp (measurable_const.mul ((netLoss_meas i s j).comp (measurable_pi_apply a)))
  let F : Strategy d := fun t => ⟨fun h => mix P (p t (score t h)),
    (measurable_of_countable (fun z => mix P (p t z))).comp (hm t)⟩
  have hf (t) : IsMarkovKernel (F t) := ⟨fun h => mix_prob (hp t (score t h))⟩
  refine ⟨F, fun t => ⟨hf t, fun h => mix_support _⟩, ?_⟩
  intro A ha δ hδ
  let Φ (t) (h : Hist d t) := ENNReal.ofReal (∑ j, w t (score t h) j)
  have hmΦ (t) : Measurable (Φ t) :=
    (measurable_of_countable (fun z : J → ℤ => ENNReal.ofReal (∑ j, w t z j))).comp (hm t)
  have step (t : ℕ) (h : Hist d t) (y : V d) (hy : y ∈ C) :
      (∫⁻ x, Φ (t+1) (Fin.snoc h (x,y)) ∂F t h) ≤ 1 * Φ t h := by
    let loss (x : P) (j : J) := netLoss i s j (x.val,y)
    let rnd (x : P) (j : J) := (⌊T * loss x j⌋ : ℝ)/T
    have hr (x j) : rnd x j ≤ loss x j := (div_le_iff₀ ht').mpr (by
      simpa [mul_comm] using Int.floor_le ((T:ℝ)*loss x j))
    have hl (x j) : |loss x j| ≤ 1 := by
      have hx := hcube (hn.1 x.property) (i j x)
      have hy' := hcube hy (i j x)
      simp only [loss,netLoss_at,abs_mul]
      split <;> simp <;> exact abs_le.mpr ⟨by linarith [hx.2,hy'.1], by linarith [hx.1,hy'.2]⟩
    let z := score t h
    have recw (x : P) (j : J) : w (t+1) (score (t+1) (Fin.snoc h (x.val,y))) j =
        w t z j * Real.exp (-cost j) * Real.exp (η j*rnd x j) := by
      unfold score w rnd loss z
      simp only [Fin.sum_univ_castSucc (n := t),Fin.snoc_castSucc,Fin.snoc_last, Int.cast_add,Nat.cast_add_one]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have inc (x j) : w t z j * Real.exp (-cost j) * Real.exp (η j*rnd x j) ≤
        w t z j + v t z j * loss x j - (1/T) * v t z j := by
      have hnorm : |η j * loss x j| ≤ η j := by
        rw [abs_mul, abs_of_pos (hη j)]; simpa using mul_le_mul_of_nonneg_left (hl x j) (hη j).le
      have he : Real.exp (η j*rnd x j) ≤ 1 + η j*loss x j + (η j)^2 := by
        apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr x j) (hη j).le)).trans
        nlinarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hnorm.trans (hη1 j)))).2,
          sq_le_sq' (abs_le.mp hnorm).1 (abs_le.mp hnorm).2]
      have hbase : Real.exp (-cost j) * (1 + cost j) ≤ 1 := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
        linarith [Real.add_one_le_exp (cost j)]
      have hh := mul_le_mul_of_nonneg_left hbase (wp t z j)
      dsimp only [v]
      dsimp only [cost] at hh ⊢
      nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg (wp t z j) (Real.exp_pos (-(η j*(1/T)+(η j)^2))).le)]
    have hs := hstep t z y hy
    change (∑ x, p t z x * ∑ j, v t z j * _) ≤ _ at hs
    have hform : (∑ x, p t z x * ∑ j, v t z j * loss x j) ≤ (1/T) * ∑ j, v t z j := by
      simpa only [loss,netLoss_at] using hs
    change (∫⁻ x, Φ (t+1) (Fin.snoc h (x,y)) ∂mix P (p t z)) ≤ _
    rw [mix_int,one_mul]
    simp only [Φ,recw,← ENNReal.ofReal_mul ((hp _ _).1 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg ((hp t z).1 x)
      (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (wp _ _ _) (Real.exp_pos _).le) (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ x, p t z x * ∑ j, (w t z j + v t z j * loss x j - (1/T) * v t z j) := by
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => inc x j) ((hp _ _).1 x)
      _ ≤ _ := by
        simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,mul_sub,mul_add,← sum_mul,(hp t z).2,one_mul]
        linarith
  have hint := potential_integral hf ha Φ hmΦ 1 (by simp) step T
  have h0 : (∫⁻ h, Φ T h ∂law F A T) ≤ 1 := by
    apply hint.trans
    simpa [Φ,w,score] using ENNReal.ofReal_le_ofReal hsum
  let a := 1/δ
  have ha0 : 0 < a := one_div_pos.mpr hδ
  have hsub : {h : Hist d T | ¬ ∀ j, (∑ t, netLoss i s j (h t)) ≤
      2 + T*η j + Real.log (1/(δ*prior j))/η j} ⊆ {h | ENNReal.ofReal a ≤ Φ T h} := by
    intro h hbad
    obtain ⟨j,hj⟩ := not_forall.mp hbad
    have hh := sum_le_sum (s := (univ : Finset (Fin T))) (fun t _ =>
      (Int.lt_floor_add_one ((T : ℝ) * netLoss i s j (h t))).le)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Int.cast_sum] at hh
    have hfloor : (∑ t, netLoss i s j (h t))-1 ≤ (score T h j : ℝ)/T := by
      apply (le_div_iff₀ ht').mpr
      dsimp [score]; linarith
    have hlog : Real.log (1/(δ*prior j)) ≤ η j*((score T h j : ℝ)/T) - T*cost j := by
      dsimp [cost]; rw [mul_add,show (T:ℝ)*(η j*(1/T))=η j by field_simp]
      have hh' := (div_lt_iff₀ (hη j)).mp (show Real.log (1/(δ*prior j))/η j <
        (∑ t, netLoss i s j (h t))-2-T*η j by linarith [lt_of_not_ge hj])
      nlinarith [mul_le_mul_of_nonneg_left hfloor (hη j).le]
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (one_div_pos.mpr (mul_pos hδ (hprior j)))] at h
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (single_le_sum (f := w T (score T _) ) (fun j _ => wp _ _ _) (mem_univ j))
    change 1/δ ≤ prior j * _
    calc
      _ = prior j * (1/(δ*prior j)) := by field_simp [ne_of_gt (hprior j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hprior j).le
  have htail := meas_ge_le_lintegral_div (μ := law F A T) (hmΦ T).aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ha0) ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans (htail.trans ?_)
  calc
    _ ≤ 1 / ENNReal.ofReal a := by gcongr
    _ = _ := by rw [show a = 1/δ from rfl, ENNReal.ofReal_div_of_pos hδ, ENNReal.ofReal_one]; simp

private lemma logprior {d k T N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkt : k ≤ T)
    (ht : 2 ≤ T) (hN : 0 < N) (hcard : N ≤ (T^d*k^2)^(k*(d+1)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1/(δ*(1/((T:ℝ)^2*((2*(d:ℝ))^k*N))))) ≤
      16*d^2*k*Real.log (T/δ) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht' : 2 ≤ (T:ℝ) := by exact_mod_cast ht
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht0 : 0 < (T:ℝ) := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have hlog : 1/2 ≤ Real.log T := (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) ht')
  have hklog := Real.log_le_log hk0 (show (k:ℝ) ≤ T by exact_mod_cast hkt)
  have hc := Real.log_le_log hN' (show (N:ℝ) ≤ ((T:ℝ)^d*(k:ℝ)^2)^(k*(d+1)) by exact_mod_cast hcard)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hc
  push_cast at hc
  have hlogd : Real.log (2*d) ≤ 4*d^2*Real.log T := by
    nlinarith [Real.log_le_sub_one_of_pos (show 0<2*(d:ℝ) by positivity),
      mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr hlog),sq_nonneg ((d:ℝ)-1)]
  have hpoly : ((k:ℝ)*(d+1))*(d+2)+2 ≤ 12*d^2*k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show 0≤(k:ℝ)*d by positivity),
      mul_nonneg (sub_nonneg.mpr hd') hk0.le]
  have hδlog := Real.log_nonpos hδ.le hδ1.le
  have hdk : 1 ≤ 16*(d:ℝ)^2*k := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℝ)^2 by nlinarith) hk0.le]
  rw [one_div, Real.log_inv, Real.log_mul hδ.ne' (by positivity), one_div, Real.log_inv,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hN'.ne',
    Real.log_pow, Real.log_pow,Real.log_div ht0.ne' hδ.ne']
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlogd hk0.le,
    mul_le_mul_of_nonneg_left hklog (show 0 ≤ 2*(k:ℝ)*(d+1) by positivity),
    mul_le_mul_of_nonneg_right hpoly (show 0 ≤ Real.log T by linarith),
    mul_le_mul_of_nonpos_right hdk hδlog]

private lemma rate_grid (T : ℕ) (ht : 2 ≤ T) (Q : ℝ) (hQ : 1 ≤ Q) (hQT : Q ≤ T) :
    ∃ m : Fin T, ∀ z ≤ Q, 2 + (T:ℝ)*((m.val+1)/T) + z/((m.val+1)/T)
      ≤ 5*Real.sqrt (T*Q) := by
  have ht' : 2 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  let a := Real.sqrt (T*Q)
  have ha : 1 ≤ a := Real.le_sqrt_of_sq_le (by nlinarith)
  have haT : a ≤ T := Real.sqrt_le_iff.mpr ⟨ht0.le,by nlinarith [mul_le_mul_of_nonneg_left hQT ht0.le]⟩
  have hs : a^2=(T:ℝ)*Q := Real.sq_sqrt (by positivity)
  let u := ⌈a⌉₊
  have hu : 1 ≤ u := Nat.ceil_pos.mpr (by linarith)
  have huT : u ≤ T := Nat.ceil_le.mpr haT
  have hlo : a ≤ u := Nat.le_ceil _
  have hhi : (u:ℝ) < a+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨⟨u-1,by omega⟩,?_⟩
  intro z hz
  have he : ((u-1 : ℕ):ℝ)+1 = u := by exact_mod_cast (by omega : u-1+1=u)
  dsimp only
  rw [he, show (T:ℝ)*(u/T:ℝ)=u by field_simp]
  have hz' : z / (u/T : ℝ) ≤ a := by
    apply (div_le_iff₀ (div_pos (by exact_mod_cast hu) ht0)).mpr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ a by linarith),
      mul_le_mul_of_nonneg_right hz ht0.le]
  change _ ≤ 5*a
  linarith

private lemma prior_sum (T : ℕ) (ht : 0 < (T:ℝ)) (A : Fin T → Type*) [∀ l,Fintype (A l)]
    (hp : ∀ l, 0 < (Fintype.card (A l):ℝ)) :
    (∑ j : (l : Fin T) × A l × Fin T, (1:ℝ)/((T:ℝ)^2*Fintype.card (A j.1))) ≤ 1 := by
  rw [Fintype.sum_sigma]
  change (∑ l : Fin T, ∑ _i : A l × Fin T, (1:ℝ)/((T:ℝ)^2*Fintype.card (A l))) ≤ 1
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have he (l : Fin T) : ((Fintype.card (A l):ℝ)*T)*(1/((T:ℝ)^2*Fintype.card (A l)))=1/T := by
    field_simp [(hp l).ne']
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> norm_num

theorem solution (d T : ℕ) (hd : 1 ≤ d) (ht : 2 ≤ T) (C : Set (Fin d → ℝ))
    (hC : C.Nonempty) (hc : Convex ℝ C) (hcomp : IsCompact C) (hcube : C ⊆ cube d) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A, IsStrategyIn C A → ∀ L : ℝ, 0 ≤ L →
      IsLipBound C L → ∀ δ : ℝ, 0 < δ →
      law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
        ∀ (k : ℕ) [NeZero k], mdsr C k π ≤
          40*d*(1+L)*Real.sqrt (k*T*Real.log (T/δ)))} ≤ ENNReal.ofReal δ := by
  classical
  letI : NeZero d := ⟨by omega⟩
  have ht0 : 0 < T := by omega
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht0
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨P,hnet,hPcard⟩ := grid_net d T ht0 C hC hcube
  let R (l : Fin T) := realizablePartitions C P (l.val+1)
  let Test (l : Fin T) := (R l) × (Fin (l.val+1) → Fin d) × (Fin (l.val+1) → Bool)
  let J := (l : Fin T) × Test l × Fin T
  let I (j : J) (x : P) := j.2.1.2.1 (j.2.1.1.val x)
  let S (j : J) (x : P) := j.2.1.2.2 (j.2.1.1.val x)
  let η (j : J) : ℝ := (j.2.2.val+1)/T
  let D (l : Fin T) := Fintype.card (Test l)
  let prior (j : J) : ℝ := 1/((T:ℝ)^2*D j.1)
  have hR (l : Fin T) : 0 < (R l).card := by
    apply card_pos.mpr
    let u := fun (_ : Fin (l.val+1)) (_ : V d) => (0:ℝ)
    refine ⟨fun x => br u x.val,mem_filter.mpr ⟨mem_univ _,u,?_,fun _ => rfl⟩⟩
    exact fun _ => ⟨by intro x hx y hy θ hθ hθ'; simp [u], by simp [u]⟩
  have hD (l : Fin T) : D l = (2*d)^(l.val+1)*(R l).card := by simp [D,Test,mul_pow]; ring
  have hDpos (l) : 0 < (D l:ℝ) := by rw [hD]; exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) (hR l)
  have hη (j) : 0 < η j := by dsimp [η]; positivity
  have hη' (j) : η j ≤ 1 := (div_le_one ht').mpr (by exact_mod_cast j.2.2.isLt)
  have hprior (j) : 0 < prior j := one_div_pos.mpr (mul_pos (sq_pos_of_pos ht') (hDpos _))
  have hsum : ∑ j, prior j ≤ 1 := prior_sum T ht' Test hDpos
  obtain ⟨F,hF,hgame⟩ := adaptive_game hc hcomp hC hcube P hnet ht0 I S η prior hη hη' hprior hsum
  have hfC : IsStrategyIn C F := fun t => ⟨(hF t).1,fun h => le_zero_iff.mp <|
    (measure_mono (Set.compl_subset_compl.mpr hnet.1)).trans ((hF t).2 h).le⟩
  refine ⟨F,hfC,?_⟩
  intro A hA L hL hlip δ hδ
  haveI := law_prob (fun t => (hF t).1) (fun t => (hA t).1) T
  by_cases hδ1 : 1 ≤ δ
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  have htlog : 1/2 ≤ Real.log (T/δ) := by
    apply le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hδ).mpr
    linarith [show 2 ≤ (T:ℝ) by exact_mod_cast ht]
  refine (measure_mono_ae ?_).trans (hgame A hA δ hδ)
  filter_upwards [law_support (P : Set _) C P.finite_toSet.measurableSet hcomp.isClosed.measurableSet hF hA T] with π hπ hbad hgood
  have hπC (t) := And.intro (hnet.1 (hπ t).1) (hπ t).2
  apply hbad
  refine ⟨hπC,?_⟩
  intro k hk
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
  let Q := 16*(d:ℝ)^2*k*Real.log (T/δ)
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_left htlog (show 0 ≤ 16*(d:ℝ)^2*k by positivity), mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℝ)^2 by nlinarith) (show 0 ≤ (k:ℝ) by positivity)]
  have he : Real.sqrt (T*Q) = 4*d*Real.sqrt (k*T*Real.log (T/δ)) := by
    rw [show (T:ℝ)*Q = (4*d:ℝ)^2 *(k*T*Real.log (T/δ)) by dsimp [Q]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  haveI : Nonempty {u : Fin k → V d → ℝ // IsUtility C u} :=
    ⟨⟨fun _ _ => 0, fun _ => ⟨by intro x hx y hy θ hθ hθ'; simp, by simp⟩⟩⟩
  apply ciSup_le
  intro u
  by_cases hsmall : k ≤ T ∧ Q ≤ T
  · obtain ⟨m,hm⟩ := rate_grid T ht Q hQ hsmall.2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
    let l : Fin T := ⟨k,hsmall.1⟩
    let ρ (x : P) := br u.val x.val
    have hρ : ρ ∈ R l := mem_filter.mpr ⟨mem_univ _,u.val,u.property,fun _ => rfl⟩
    have hnP : 1 ≤ P.card := by
      obtain ⟨x,hx⟩ := hC; obtain ⟨z,hz,-⟩ := hnet.2 x hx
      exact card_pos.mpr ⟨z,hz⟩
    have hN := lemma_6 d (k+1) C hc hcomp hcube P hnet.1
    have hpbound : Real.log (1/(δ * (1/((T:ℝ)^2*D l)))) ≤ Q := by
      rw [hD]; push_cast
      apply logprior hd (by omega) hsmall.1 ht (hR l) _ δ hδ (lt_of_not_ge hδ1)
      exact (hN.1.trans (hN.2 hnP)).trans (by gcongr)
    have hbias : totalBias π ρ ≤ 5*Real.sqrt (T*Q) := by
      apply (partition_loss π (fun t => (hπ t).1) ρ _).2
      intro idx sign
      let j : J := ⟨l,(⟨⟨ρ,hρ⟩,idx,sign⟩),m⟩
      apply le_trans _ ((hgood j).trans (hm _ hpbound))
      apply le_of_eq
      apply sum_congr rfl
      intro t _
      exact (netLoss_at I S j (⟨_,(hπ t).1⟩ : P) (π t).2).symm
    have heq : totalBias π ρ = ∑ a, bias π (brRegion C u.val a) := by
      unfold totalBias; apply sum_congr rfl; intro a _
      unfold bias; congr 1; apply sum_congr rfl; intro t _
      have hp : (π t).1 ∈ P := (hπ t).1
      simp [brRegion,(hπC t).1,hp,ρ]
    rw [heq,he] at hbias
    have hdsr := lemma_1 C hc hcomp u.val u.property L (fun a => hlip _ (u.property a).1 (u.property a).2) π hπC
    nlinarith [mul_le_mul_of_nonneg_left hbias (show 0≤2*L by linarith),
      mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (Real.sqrt_nonneg ((k+1:ℕ)*T*Real.log (T/δ)))]
  · have hTQ : (T:ℝ) ≤ Q := by
      rcases not_and_or.mp hsmall with h|h
      · have htk : (T:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
        dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_left htlog (show 0 ≤ 16*(d:ℝ)^2*k by positivity),mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℝ)^2 by nlinarith) (show 0 ≤ (k:ℝ) by positivity)]
      · exact le_of_not_ge h
    have htS : (T:ℝ) ≤ Real.sqrt (T*Q) := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hTQ ht'.le])
    apply ciSup_le
    intro φ
    calc
      _ ≤ ∑ _t : Fin T, (1:ℝ) := sum_le_sum fun t _ => by
        linarith [(u.property (φ (br u.val (π t).1))).2 _ (hπC t).2 |>.2,
          (u.property (br u.val (π t).1)).2 _ (hπC t).2 |>.1]
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        rw [he] at htS
        nlinarith [mul_nonneg hL (mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (Real.sqrt_nonneg ((k:ℝ)*T*Real.log (T/δ))))]
