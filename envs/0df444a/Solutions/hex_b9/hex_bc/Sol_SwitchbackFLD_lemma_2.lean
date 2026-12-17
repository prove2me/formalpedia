-- Prove2me | solution 1 for SwitchbackFLD.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:59:45.940899+00:00
-- url     : https://prove2.me/submissions/07738305-017d-49c3-b5e8-cef67f278a35

import Theorems.hex_29.hex_82.Thm_SwitchbackFLD_exists_bounded_optimal_value
open SwitchbackFLD Filter Topology

section
variable {K : ℕ} {q : Fin (K+1) → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
include hq hs in
private theorem avg_bound (a b : Fin (K+1) → ℝ) {r : ℝ} (hr : ∀ i, |a i - b i| ≤ r) :
    |(∑ i, q i * a i) - ∑ i, q i * b i| ≤ r := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |q i * a i - q i * b i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, q i * r := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul, abs_of_pos (hq i)]
      exact mul_le_mul_of_nonneg_left (hr i) (hq i).le
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end

private theorem perpetual_scalar {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (γ v : ℝ) (hg : 0 ≤ γ) (hg1 : γ < 1) :
    ∃ w : ℝ, w = γ * ∑ i, q i * max (v - S i) w ∧
      ∀ p : ℝ, w ≤ v-p ↔ p + optionValue S q γ p ≤ v := by
  let f (w : ℝ) := γ * ∑ i, q i * max (v - S i) w
  have lip (x y : ℝ) : |f x - f y| ≤ γ * |x - y| := by
    unfold f
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (avg_bound hq hs _ _ fun i => by
      simpa [max_comm] using abs_max_sub_max_le_abs x y (v - S i)) hg
  have hf : ContractingWith ⟨γ,hg⟩ f :=
    ⟨hg1, LipschitzWith.of_dist_le_mul fun x y => lip x y⟩
  let w := hf.fixedPoint f
  have hw : f w = w := hf.fixedPoint_isFixedPt
  refine ⟨w, hw.symm, fun p => ?_⟩
  have test : w ≤ v-p ↔ f (v-p) ≤ v-p := by
    have l := lip w (v-p)
    rw [hw] at l
    constructor
    · intro h
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at l
      linarith [neg_le_abs (w - f (v-p)), mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr h)]
    · intro h
      by_contra! h'
      rw [abs_of_pos (sub_pos.mpr h')] at l
      linarith [le_abs_self (w - f (v-p)), mul_pos (sub_pos.mpr hg1) (sub_pos.mpr h')]
  rw [test]
  have m (i) : max (v-S i) (v-p) = (v-p) + max (p-S i) 0 := by
    rcases le_total (S i) p with h|h <;> simp [max_def] <;> split_ifs <;> linarith
  unfold f optionValue
  simp_rw [m, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, div_mul_eq_mul_div]
  constructor
  · intro h
    apply (le_sub_iff_add_le').mp
    apply (div_le_iff₀ (sub_pos.mpr hg1)).mpr
    linarith only [h]
  · intro h
    have := (div_le_iff₀ (sub_pos.mpr hg1)).mp ((le_sub_iff_add_le').mpr h)
    linarith only [this]

open MeasureTheory ProbabilityTheory
private theorem app_meas {n : ℕ} (h : Hist n) {u : Entry → Entry} (hu : Measurable u) :
    Measurable (fun x => Fin.snoc (α := fun _ => Entry) h (u x)) := by
  apply measurable_pi_lambda
  intro j
  induction j using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hu
  | cast j => simpa only [Fin.snoc_castSucc] using (measurable_const : Measurable fun _ : Entry => h j)

private theorem cont_interval {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (δ γ : ℝ) (hd : δ ∈ Set.Icc 0 1) (hg : 0 ≤ γ) (b : PostBelief)
    {J : (n : ℕ) → Hist n → ℝ} {n : ℕ} (h : Hist n) (hm : Measurable (J (n+1)))
    {l u : ℝ} (hb : ∀ z, J (n+1) z ∈ Set.Icc l u) :
    contValue S q δ γ b J h ∈ Set.Icc (γ*l) (γ*u) := by
  letI := b.isMarkov n
  have expect {f : Entry → Entry} (hf : Measurable f) :
      (∫ x, J _ (Fin.snoc (α := fun _ => Entry) h (f x)) ∂(b.κ n h)) ∈ Set.Icc l u := by
    have hi : Integrable (fun x => J _ (Fin.snoc (α := fun _ => Entry) h (f x))) (b.κ n h) :=
      (integrable_const (max (-l) u)).mono' ((hm.comp (app_meas h hf)).aestronglyMeasurable)
        (ae_of_all _ fun x => abs_le.mpr ⟨by have := (hb (Fin.snoc (α := fun _ => Entry) h (f x))).1; grind, (hb _).2.trans (le_max_right ..)⟩)
    constructor
    · simpa using integral_mono (μ := b.κ n h) (integrable_const l) hi (fun x => (hb _).1)
    · simpa using integral_mono (μ := b.κ n h) hi (integrable_const u) (fun x => (hb _).2)
  have avg {f : Fin (K+1) → ℝ} (hf : ∀ i, f i ∈ Set.Icc l u) : (∑ i, q i * f i) ∈ Set.Icc l u :=
    ⟨by simpa [← Finset.sum_mul, hs] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          mul_le_mul_of_nonneg_left (hf i).1 (hq i).le),
     by simpa [← Finset.sum_mul, hs] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          mul_le_mul_of_nonneg_left (hf i).2 (hq i).le)⟩
  have mix {a c : ℝ} (ha : a ∈ Set.Icc l u) (hc : c ∈ Set.Icc l u) :
      (1-δ)*a+δ*c ∈ Set.Icc l u := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr ha.1),mul_nonneg hd.1 (sub_nonneg.mpr hc.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr ha.2),mul_nonneg hd.1 (sub_nonneg.mpr hc.2)]
  have scale {x : ℝ} (hx : x ∈ Set.Icc l u) : γ*x ∈ Set.Icc (γ*l) (γ*u) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 hg, mul_le_mul_of_nonneg_left hx.2 hg⟩
  unfold contValue
  split_ifs
  · exact scale (mix (avg fun i => hb _) (expect (measurable_fst.prodMk measurable_const)))
  · exact scale (expect measurable_id)

private theorem opt_interval {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (δ v γ : ℝ) (hd : δ ∈ Set.Icc 0 1) (hv : 0 ≤ v) (hg : 0 ≤ γ)
    (hg1 : γ < 1) (b : PostBelief) {J} (hJ : IsOptimalValue S q δ v γ b J)
    (n : ℕ) (h : Hist (n+1)) : J (n+1) h ∈ Set.Icc 0 v := by
  obtain ⟨M,hM⟩ := hJ.2.1
  have bd (k) : ∀ n h, J (n+1) h ∈ Set.Icc (-(γ^k * M)) (v+γ^k*M) := by
    induction k with
    | zero =>
      intro n z
      have hh := abs_le.mp (hM _ z)
      simp only [pow_zero, one_mul]
      exact ⟨hh.1, by linarith [hh.2]⟩
    | succ k ih =>
      intro n z
      have hh := cont_interval S q hq hs δ γ hd hg b z (hJ.1 _) (ih (n+1))
      rw [hJ.2.2]
      have ha : 0 ≤ γ^k*M := mul_nonneg (pow_nonneg hg _) ((abs_nonneg _).trans (hM _ z))
      constructor
      · apply le_max_of_le_right
        rw [pow_succ]; linarith only [hh.1]
      · apply max_le
        · have hm0 := mul_nonneg hg ha
          have hp0 := (z (Fin.last n)).1.2
          rw [pow_succ]; nlinarith
        · rw [pow_succ]; nlinarith [hh.2, mul_nonneg (sub_nonneg.mpr hg1.le) hv]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hg hg1).mul_const M
  exact ⟨by simpa using le_of_tendsto_of_tendsto' ht.neg tendsto_const_nhds fun k => (bd k n h).1,
    by simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.add ht) fun k => (bd k n h).2⟩

private theorem finite_compare {K : ℕ} (S q : Fin (K+1) → ℝ) (hS : ∀ i, 0 ≤ S i)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) (δ v γ w : ℝ) (hd : δ ∈ Set.Icc 0 1)
    (hv : 0 ≤ v) (hg : 0 ≤ γ) (hg1 : γ < 1) (b : PostBelief) {J}
    (hJ : IsOptimalValue S q δ v γ b J) (hw : w = γ * ∑ i, q i * max (v-S i) w)
    (hwi : w ∈ Set.Icc 0 v) {n : ℕ} (h : Hist n) (ho : Ongoing h) :
    |contValue S q δ γ b J h - w| ≤ γ*δ*v/(1-γ) := by
  let E := γ*δ*v/(1-γ)
  have he : 0 ≤ E := div_nonneg (mul_nonneg (mul_nonneg hg hd.1) hv) (sub_nonneg.mpr hg1.le)
  have balance : γ*E + γ*δ*v = E := by unfold E; field_simp [ne_of_gt (sub_pos.mpr hg1)]; ring
  have interval := opt_interval S q hq hs δ v γ hd hv hg hg1 b hJ
  let ext {m : ℕ} (z : Hist m) (i : Fin (K+1)) := Fin.snoc (α := fun _ => Entry) z ((S i).toNNReal,false)
  let B := ∑ i, q i * max (v-S i) w
  have hB : B ∈ Set.Icc 0 v := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (le_max_of_le_right hwi.1)
    · simpa [B, ← Finset.sum_mul, hs] using Finset.sum_le_sum (s:=Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (hS i)) hwi.2) (hq i).le)
  have bd (k : ℕ) : ∀ {m} (z : Hist m), Ongoing z → |contValue S q δ γ b J z - w| ≤ γ^k*v + E := by
    induction k with
    | zero =>
      intro m z hz
      have hi := cont_interval S q hq hs δ γ hd hg b z (hJ.1 _) (interval m)
      rw [pow_zero,one_mul,abs_le]
      constructor <;> nlinarith [hi.1,hi.2,hwi.1,hwi.2,mul_nonneg (sub_nonneg.mpr hg1.le) hv]
    | succ k ih =>
      intro m z hz
      letI := b.isMarkov m
      let A := ∑ i, q i * J _ (ext z i)
      let D := ∫ x : Entry, J _ (Fin.snoc (α := fun _ => Entry) z (x.1,true)) ∂(b.κ m z)
      have hm := (hJ.1 (m+1)).comp (app_meas z (measurable_fst.prodMk (measurable_const (a:=true))))
      have hint : Integrable (fun x : Entry => J _ (Fin.snoc (α := fun _ => Entry) z (x.1,true))) (b.κ m z) :=
        (integrable_const v).mono' hm.aestronglyMeasurable (ae_of_all _ fun x =>
          (abs_of_nonneg (interval m _).1).trans_le (interval m _).2)
      have hD : D ∈ Set.Icc 0 v := ⟨integral_nonneg fun _ => (interval _ _).1, by
        simpa [D] using integral_mono hint (integrable_const v) (fun x => (interval m _).2)⟩
      have hDB : |D-B| ≤ v := abs_le.mpr ⟨by linarith [hD.1,hB.2], by linarith [hD.2,hB.1]⟩
      have hAB : |A-B| ≤ γ^k*v+E := by
        apply avg_bound hq hs
        intro i
        have hz' : Ongoing (ext z i) := by
          intro j; induction j using Fin.lastCases with
          | last => simp [ext]
          | cast j => simpa [ext] using hz j
        have val := hJ.2.2 m (ext z i)
        simp only [ext, Fin.snoc_last, Real.coe_toNNReal _ (hS i)] at val
        rw [val]
        apply le_trans _ (ih _ hz')
        simpa only [max_comm (v-S i)] using abs_max_sub_max_le_abs (contValue S q δ γ b J (ext z i)) w (v-S i)
      have eq : contValue S q δ γ b J z - w = γ*((1-δ)*(A-B)+δ*(D-B)) := by
        rw [show w = γ*B from hw]
        simp only [contValue, if_pos hz, A, B, D, ext]
        ring
      rw [eq, abs_mul, abs_of_nonneg hg]
      calc
        _ ≤ γ * ((1-δ)*|A-B| + δ*|D-B|) := by
          apply mul_le_mul_of_nonneg_left _ hg
          simpa [abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (sub_nonneg.mpr hd.2)] using abs_add_le ((1-δ)*(A-B)) (δ*(D-B))
        _ ≤ γ*((γ^k*v+E)+δ*v) := by
          apply mul_le_mul_of_nonneg_left _ hg
          exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [hd.1])).trans hAB) (mul_le_mul_of_nonneg_left hDB hd.1)
        _ = _ := by rw [pow_succ]; linarith only [balance]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hg hg1).mul_const v).add_const E
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun k => bd k h ho
theorem solution {K : ℕ} (S q : Fin (K + 1) → ℝ) (V pbar Γ : ℝ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hSanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hΓ : Γ < 1) (v γ : ℝ) (hv : 0 ≤ v ∧ v ≤ V) (hγ : 0 ≤ γ ∧ γ < Γ)
    (b : PostBelief) (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) {n : ℕ} (ι : Fin (n + 1) → Fin (K + 1)) :
    (S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) +
          Γ * max V pbar / (1 - Γ) ^ 2 * δ ≤ v →
        Buys S q δ v γ b (expHist S ι)) ∧
      (v < S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) -
          Γ * max V pbar / (1 - Γ) ^ 2 * δ →
        ¬ Buys S q δ v γ b (expHist S ι))  := by
  let p := S (ι (Fin.last n))
  let x := v - p
  let f (z : ℝ) := γ * ∑ i, q i * max (v-S i) z
  let C := Γ * max V pbar / (1-Γ)^2 * δ
  let E := γ*δ*v/(1-γ)
  have hg1 := hγ.2.trans hΓ
  have hgpos := sub_pos.mpr hg1
  have hgpos' := sub_pos.mpr hΓ
  have hG := hγ.1.trans hγ.2.le
  have hV := hv.1.trans hv.2
  obtain ⟨w, hw, test⟩ := perpetual_scalar S q hq hqsum γ v hγ.1 hg1
  have mono : Monotone f := fun a b h => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max_left _ h) (hq i).le) hγ.1
  have wlo : 0 ≤ w := by
    have hh : γ*w ≤ w := calc
      _ = γ*∑ i, q i*w := by rw [← Finset.sum_mul, hqsum, one_mul]
      _ ≤ γ * ∑ i, q i * max (v-S i) w := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right (v-S i) w) (hq i).le) hγ.1)
      _ = w := hw.symm
    by_contra! hn; nlinarith [mul_pos hgpos (neg_pos.mpr hn)]
  have whi : w ≤ v := by
    have mz (i) : max (0-S i) 0 = 0 := max_eq_right (by linarith [(hS i).1])
    have hh := (test 0).2 (by simp only [optionValue, mz, mul_zero, Finset.sum_const_zero, add_zero]; exact hv.1)
    simpa using hh
  have eq : x-f x = (1-γ)*(v-(p+optionValue S q γ p)) := by
    have m (i) : max (v-S i) x = x + max (p-S i) 0 := by dsimp [x]; grind
    unfold f optionValue
    simp_rw [m,mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,hqsum,one_mul]
    dsimp [x]; field_simp [hgpos.ne']; ring
  have EC : E ≤ C*(1-γ) := by
    apply (div_le_iff₀ hgpos).mp
    calc
      _ = γ*v/(1-γ)^2 * δ := by unfold E; field_simp [hgpos.ne'] <;> ring
      _ ≤ C := by
        unfold C
        gcongr <;> first | exact hδ.1.le | exact hv.1 | exact hγ.2.le | exact hv.2.trans (le_max_left ..) | linarith [hγ.2]
  have C0 : 0 ≤ C := mul_nonneg (div_nonneg (mul_nonneg hG (hV.trans (le_max_left ..))) (sq_nonneg _)) hδ.1.le
  have obs : ((expHist S ι (Fin.last n)).1 : ℝ) = p := Real.coe_toNNReal _ (hS _).1
  have cmp {J} (hj : IsOptimalValue S q δ v γ b J) :=
    finite_compare S q (fun i => (hS i).1) hq hqsum δ v γ w ⟨hδ.1.le,hδ.2.le⟩ hv.1 hγ.1 hg1 b hj hw
      ⟨wlo,whi⟩ (expHist S ι) (fun _ => rfl)
  change (p + optionValue S q γ p + C ≤ v → _) ∧ (v < p + optionValue S q γ p - C → _)
  constructor
  · intro threshold
    have hle : w ≤ x := (test p).2 (by linarith)
    have hfx : w ≤ f x := (show w = f w from hw).trans_le (mono hle)
    obtain ⟨J,hJ,_⟩ := exists_bounded_optimal_value S q (fun i => (hq i).le) hqsum δ v γ ⟨hδ.1.le,hδ.2.le⟩ hv.1 ⟨hγ.1,hg1.le⟩ b
    refine ⟨J,hJ,?_⟩
    rw [obs]; change _ ≤ x
    nlinarith only [eq, EC, hfx, (abs_le.mp (cmp hJ)).2, mul_le_mul_of_nonneg_left (show C ≤ v-(p+optionValue S q γ p) by linarith) hgpos.le]
  · intro threshold
    have hlt : x < w := lt_of_not_ge (fun hh => by have := (test p).1 hh; linarith)
    have hfx : f x ≤ w := (mono hlt.le).trans_eq hw.symm
    rintro ⟨J,hJ,hbuy⟩
    rw [obs] at hbuy; change _ ≤ x at hbuy
    nlinarith only [eq, EC, hfx, hbuy, (abs_le.mp (cmp hJ)).1, mul_lt_mul_of_pos_left (show v-(p+optionValue S q γ p) < -C by linarith) hgpos]
