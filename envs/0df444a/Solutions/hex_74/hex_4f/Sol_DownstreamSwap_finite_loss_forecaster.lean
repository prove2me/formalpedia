-- Prove2me | solution 1 for DownstreamSwap.finite_loss_forecaster
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:35.797311+00:00
-- url     : https://prove2.me/submissions/aa0f06f7-e118-4a8c-adfe-b3b6ec3653c4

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

private lemma exp_step {X J : Type*} [Fintype X] [Fintype J] (p : X → ℝ)
    (hp : p ∈ stdSimplex ℝ X) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (l r : X → J → ℝ) (hl : ∀ x j, |l x j| ≤ 1) (hr : ∀ x j, r x j ≤ l x j)
    (η ε : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hstep : (∑ x, p x * ∑ j, w j * l x j) ≤ ε * ∑ j, w j) :
    (∑ x, p x * ∑ j, w j * Real.exp (η * r x j)) ≤
      Real.exp (η * ε + η^2) * ∑ j, w j := by
  have hex (x j) : Real.exp (η * r x j) ≤ 1 + η * l x j + η^2 := by
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr x j) hη.le)).trans
    have hnorm : |η * l x j| ≤ η := by
      rw [abs_mul, abs_of_pos hη]; simpa using mul_le_mul_of_nonneg_left (hl x j) hη.le
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hnorm.trans hη1))).2
    nlinarith [sq_le_sq' (abs_le.mp hnorm).1 (abs_le.mp hnorm).2]
  have eq1 (x) : (∑ j, w j * (1 + η * l x j + η^2)) =
      (1+η^2)*(∑ j,w j) + η * ∑ j,w j*l x j := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  calc
    _ ≤ ∑ x, p x * ∑ j, w j * (1 + η * l x j + η^2) := by
      apply sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (hp.1 x)
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (hex x j) (hw j)
    _ = (1+η^2)*(∑ j,w j) + η * (∑ x,p x*∑ j,w j*l x j) := by
      simp_rw [eq1, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ ≤ (1 + (η*ε+η^2)) * ∑ j,w j := by
      nlinarith [mul_le_mul_of_nonneg_left hstep hη.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (η*ε+η^2)])
        (sum_nonneg fun j _ => hw j)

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

private lemma game {d T : ℕ} {C : Set (V d)} (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hC : C.Nonempty) (hcube : C ⊆ cube d) (P : Finset (V d)) (hn : IsLinftyNet C P (1/T))
    (ht : 0 < T) {J : Type*} [Fintype J] (i : J → P → Fin d) (s : J → P → Bool)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ F : Strategy d, IsStrategyIn (P : Set _) F ∧ ∀ A, IsStrategyIn C A →
    ∀ B : ℝ, (law F A T) {h | ∃ j, B < ∑ t, netLoss i s j (h t)} ≤
      ENNReal.ofReal ((Fintype.card J : ℝ) * Real.exp
        (T * (η * (1/T) + η^2) - η * (B-1))) := by
  classical
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  let score (t : ℕ) (h : Hist d t) (j : J) : ℤ := ∑ a, ⌊T * netLoss i s j (h a)⌋
  let w (z : J → ℤ) (j : J) := Real.exp (η*((z j : ℝ)/T))
  have wp (z : J → ℤ) (j : J) : 0 ≤ w z j := (Real.exp_pos _).le
  choose p hp hstep using fun z : J → ℤ => minimax_step hc hcomp hC P hn (w z) (wp z) i s
  have hm (t) : Measurable (score t) := by
    apply measurable_pi_lambda
    intro j
    apply Finset.measurable_fun_sum
    intro a _
    apply Int.measurable_floor.comp
    exact measurable_const.mul ((netLoss_meas i s j).comp (measurable_pi_apply a))
  let F : Strategy d := fun t => ⟨fun h => mix P (p (score t h)),
    (measurable_of_countable (fun z => mix P (p z))).comp (hm t)⟩
  have hf (t) : IsMarkovKernel (F t) := ⟨fun h => mix_prob (hp (score t h))⟩
  refine ⟨F, fun t => ⟨hf t, fun h => mix_support _⟩, ?_⟩
  intro A ha B
  let Φ (t) (h : Hist d t) := ENNReal.ofReal (∑ j, w (score t h) j)
  have hmΦ (t) : Measurable (Φ t) :=
    (measurable_of_countable (fun z : J → ℤ => ENNReal.ofReal (∑ j, w z j))).comp (hm t)
  let b := Real.exp (η*(1/T)+η^2)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have step (t : ℕ) (h : Hist d t) (y : V d) (hy : y ∈ C) :
      (∫⁻ x, Φ (t+1) (Fin.snoc h (x,y)) ∂F t h) ≤ ENNReal.ofReal b * Φ t h := by
    let loss (x : P) (j : J) := netLoss i s j (x.val,y)
    let rnd (x : P) (j : J) := (⌊T * loss x j⌋ : ℝ)/T
    have hr (x j) : rnd x j ≤ loss x j := (div_le_iff₀ ht').mpr (by
      simpa [mul_comm] using Int.floor_le ((T:ℝ)*loss x j))
    have hl (x j) : |loss x j| ≤ 1 := by
      have hx := hcube (hn.1 x.property) (i j x)
      have hy' := hcube hy (i j x)
      simp only [loss,netLoss_at,abs_mul]
      split <;> simp <;> exact abs_le.mpr ⟨by linarith [hx.2,hy'.1], by linarith [hx.1,hy'.2]⟩
    have hs := exp_step _ (hp (score t h)) _ (wp (score t h)) loss rnd hl hr η (1/T)
      hη hη1 (by simpa only [loss,netLoss_at] using hstep (score t h) y hy)
    have recw (x : P) (j : J) : w (score (t+1) (Fin.snoc h (x.val,y))) j =
        w (score t h) j * Real.exp (η*rnd x j) := by
      unfold score w rnd loss
      simp only []
      rw [Fin.sum_univ_castSucc (n := t)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.cast_add, add_div, mul_add, Real.exp_add]
    change (∫⁻ x, Φ (t+1) (Fin.snoc h (x,y)) ∂mix P (p (score t h))) ≤ _
    rw [mix_int]
    simp only [Φ, recw, ← ENNReal.ofReal_mul ((hp _).1 _), ← ENNReal.ofReal_mul hb]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · exact ENNReal.ofReal_le_ofReal hs
    · intro x _
      exact mul_nonneg ((hp _).1 x) (sum_nonneg fun j _ => mul_nonneg (wp _ _) (Real.exp_pos _).le)
  have hint := potential_integral hf ha Φ hmΦ (ENNReal.ofReal b) ENNReal.ofReal_ne_top step T
  let a := Real.exp (η * (B-1))
  have ha0 : 0 < a := Real.exp_pos _
  have hsub : {h : Hist d T | ∃ j, B < ∑ t, netLoss i s j (h t)} ⊆
      {h | ENNReal.ofReal a ≤ Φ T h} := by
    rintro h ⟨j,hj⟩
    have hh := sum_le_sum (s := (univ : Finset (Fin T))) (fun t _ =>
      (Int.lt_floor_add_one ((T : ℝ) * netLoss i s j (h t))).le)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Int.cast_sum] at hh
    have hbound : B-1 ≤ (score T h j : ℝ)/T := by
      apply (le_div_iff₀ ht').mpr
      dsimp [score]
      nlinarith [mul_le_mul_of_nonneg_left hj.le ht'.le]
    exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbound hη.le)).trans
      (single_le_sum (f := w (score T h)) (fun j _ => wp _ _) (mem_univ j)))
  have h0 : Φ 0 (fun i => Fin.elim0 i) = ENNReal.ofReal (Fintype.card J : ℝ) := by
    simp [Φ, w, score]
  have hp0 := (meas_ge_le_lintegral_div (μ := law F A T) (hmΦ T).aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ha0) ENNReal.ofReal_ne_top)
  refine (measure_mono hsub).trans (hp0.trans ?_)
  rw [h0] at hint
  calc
    _ ≤ ((ENNReal.ofReal b)^T * ENNReal.ofReal (Fintype.card J:ℝ)) / ENNReal.ofReal a := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (pow_nonneg hb _),
        ← ENNReal.ofReal_div_of_pos ha0]
      congr 1
      simp only [a,b,Real.exp_sub,Real.exp_nat_mul]
      ring
theorem solution (d k T : ℕ) [NeZero d] [NeZero k] (hT : 2 ≤ T)
    (C : Set (Fin d → ℝ)) (hC : C.Nonempty) (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hcube : C ⊆ cube d) (P : Finset (Fin d → ℝ)) (hnet : IsLinftyNet C P (1/T))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
      law F A T {π | ¬ (∃ hp : ∀ t, (π t).1 ∈ P, (∀ t, (π t).2 ∈ C) ∧
        ∀ ρ ∈ realizablePartitions C P k, ∀ (I : Fin k → Fin d) (s : Fin k → Bool),
        (∑ t, let a := ρ ⟨(π t).1, hp t⟩
              (if s a then (1:ℝ) else -1) * ((π t).2 (I a) - (π t).1 (I a))) ≤
        min (T:ℝ) (8 * Real.sqrt (T * Real.log (((2 * (d:ℝ))^k *
          (realizablePartitions C P k).card) / δ)) + 1))} ≤ ENNReal.ofReal δ := by
  classical
  let R := realizablePartitions C P k
  let J := R × (Fin k → Fin d) × (Fin k → Bool)
  let I (j : J) (x : P) := j.2.1 (j.1.val x)
  let S (j : J) (x : P) := j.2.2 (j.1.val x)
  let D := (2*(d:ℝ))^k * R.card
  have hcD : (Fintype.card J : ℝ) = D := by
    simp [D,J, mul_pow]; ring
  have hR : 0 < R.card := by
    apply card_pos.mpr
    let u := fun (_ : Fin k) (_ : V d) => (0:ℝ)
    refine ⟨fun x => br u x.val,mem_filter.mpr ⟨mem_univ _,u,?_,fun _ => rfl⟩⟩
    exact fun _ => ⟨by intro x hx y hy θ hθ hθ'; simp [u], by simp [u]⟩
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hpow : (2:ℝ) ≤ (2*(d:ℝ))^k := calc
    _ ≤ (2*(d:ℝ))^1 := by rw [pow_one]; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hk
  have hD : 2 ≤ D := calc
    (2:ℝ) = 2^1 * 1 := by norm_num
    _ ≤ _ := by dsimp [D]; gcongr <;> first | exact_mod_cast hR | simpa using hpow
  have ht : 0 < T := by omega
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  let q := Real.log (D/δ)
  have hq : 1/2 ≤ q := by
    apply le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hq0 : 0 < q := by linarith
  let η := min 1 (Real.sqrt (q/T))
  have hη : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hq0 ht'))
  obtain ⟨F,hF,hgame⟩ := game hc hcomp hC hcube P hnet ht I S η hη (min_le_left _ _)
  refine ⟨F,fun t => ⟨(hF t).1,fun h => le_zero_iff.mp <|
    (measure_mono (Set.compl_subset_compl.mpr hnet.1)).trans (hF t |>.2 h).le⟩,?_⟩
  intro A hA
  let B := 8*Real.sqrt (T*q)+1
  have hgood := law_support (P : Set _) C P.finite_toSet.measurableSet hcomp.isClosed.measurableSet hF hA T
  have recover (π : Hist d T) (hπ : ∀ t, (π t).1 ∈ P ∧ (π t).2 ∈ C)
      (hB : ∀ j, (∑ t, netLoss I S j (π t)) ≤ B) :
      ∃ hp : ∀ t, (π t).1 ∈ P, (∀ t, (π t).2 ∈ C) ∧
      ∀ ρ ∈ realizablePartitions C P k, ∀ (idx : Fin k → Fin d) (s : Fin k → Bool),
      (∑ t, let a := ρ ⟨(π t).1,hp t⟩
            (if s a then (1:ℝ) else -1)*((π t).2 (idx a) - (π t).1 (idx a))) ≤ min (T:ℝ) B := by
    refine ⟨fun t => (hπ t).1,fun t => (hπ t).2,?_⟩
    intro ρ hρ idx s
    apply le_min
    · apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
      intro t _
      dsimp only
      have hx := hcube (hnet.1 (hπ t).1) (idx (ρ ⟨_,(hπ t).1⟩))
      have hy := hcube (hπ t).2 (idx (ρ ⟨_,(hπ t).1⟩))
      split <;> simp only [one_mul,neg_one_mul] <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · refine (le_of_eq (sum_congr rfl (fun t _ => ?_))).trans (hB (⟨ρ,hρ⟩,idx,s))
      exact (netLoss_at I S (⟨ρ,hρ⟩,idx,s) (⟨_,(hπ t).1⟩ : P) (π t).2).symm
  by_cases hqt : q ≤ T
  · have hh : η = Real.sqrt (q/T) := min_eq_right ((Real.sqrt_le_iff).mpr
        ⟨by norm_num, by rw [one_pow]; exact (div_le_one ht').mpr hqt⟩)
    have hsq : η^2*T=q := by rw [hh, Real.sq_sqrt (by positivity)]; field_simp
    have he : η*Real.sqrt (T*q) = q := by
      rw [hh, ← Real.sqrt_mul (by positivity), show q/(T:ℝ)*(T*q)=q^2 by field_simp,
        Real.sqrt_sq hq0.le]
    have hηq : η ≤ 2*q := (min_le_left _ _).trans (by linarith)
    have htail : D * Real.exp (T * (η*(1/T)+η^2) - η*(B-1)) ≤ δ := by
      have he' : (T:ℝ) * (η*(1/T)+η^2) - η*(B-1) ≤ -q := by
        dsimp [B]
        rw [mul_add, show (T:ℝ)*(η*(1/T)) = η by field_simp]
        nlinarith [hsq,he]
      have h := Real.exp_le_exp.mpr he'
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hδ)] at h
      calc
        _ ≤ D*(D/δ)⁻¹ := mul_le_mul_of_nonneg_left h (by linarith)
        _ = _ := by field_simp
    refine (measure_mono_ae ?_).trans ((hgame A hA B).trans ?_)
    · filter_upwards [hgood] with π hπ hbad
      by_contra! hnot
      exact hbad (recover π hπ (fun j => le_of_not_gt fun hh => hnot ⟨j,hh⟩))
    · rw [hcD]
      exact ENNReal.ofReal_le_ofReal htail
  · have htB : (T:ℝ) ≤ B := by
      have h : (T:ℝ) ≤ Real.sqrt (T*q) := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hqt) ht'.le])
      dsimp [B]; linarith
    apply le_trans (b := 0) _ (by positivity)
    apply le_of_eq
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hgood] with π hπ
    intro hbad
    apply hbad (recover π hπ ?_)
    intro j
    apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simpa using htB)
    intro t _
    let x : P := ⟨(π t).1,(hπ t).1⟩
    rw [show netLoss I S j (π t) = _ from netLoss_at I S j x (π t).2]
    have hx := hcube (hnet.1 x.property) (I j x)
    have hy := hcube (hπ t).2 (I j x)
    split <;> simp only [one_mul,neg_one_mul] <;> linarith [hx.1,hx.2,hy.1,hy.2]
