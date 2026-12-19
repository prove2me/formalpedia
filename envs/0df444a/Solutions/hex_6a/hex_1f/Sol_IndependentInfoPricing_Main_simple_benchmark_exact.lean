-- Prove2me | solution 1 for IndependentInfoPricing.Main.simple_benchmark_exact
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:51.173484+00:00
-- url     : https://prove2.me/submissions/369ea4b1-dbec-49f6-adc9-938197cdb778

import Definitions.hex_31.hex_3a.Def_IndependentInfoPricing_Main_Diagonal

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma valid_activation {p : Values ι} (hp : ∀ i, 0 ≤ p i) : ValidMenu (activation p) := by
  classical
  refine ⟨by simp [HasFree, activation], ?_⟩
  intro e he
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · exact ⟨Finset.sum_nonneg fun i _ => hp i, fun i => by by_cases hi : i ∈ T <;> simp [hi]⟩
  · simp
  · simp

private lemma deact_free (p : Values ι) : HasFree (deactivation p) := by
  classical
  simp [HasFree, deactivation]

private lemma rev_entry (p : Values ι) (e : Values ι × ℝ) :
    e ∈ activation p ↔ (1 - e.1, e.2) ∈ deactivation p := by
  classical
  have rev (T : Finset ι) : 1 - (fun i => if i ∈ T then (1:ℝ) else 0) =
      (fun i => if i ∈ (Finset.univ \ T) then (1:ℝ) else 0) := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  constructor
  · intro he
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩)
      simp only [rev, ← Finset.compl_eq_univ_sdiff, compl_compl]
    · simpa using (deact_free p).2
    · simpa using (deact_free p).1
  · have back (z : Values ι × ℝ) (hz : z ∈ deactivation p) : (1-z.1,z.2) ∈ activation p := by
      rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨T,_,rfl⟩ | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
          (Finset.subset_univ _), ?_⟩)
        simp only [rev]
      · simpa using hf.2
      · simpa using hf.1
    intro he
    simpa using back _ he

private lemma dot_rev (v x : Values ι) : dot v (1-x) = (∑ i, v i) + dot (-v) x := by
  rw [dot, dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma deact_payment (p v : Values ι) :
    menuPayment false (activation p) (-v) = menuPayment false (deactivation p) v := by
  classical
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  obtain ⟨x,hx,_,px,hmax⟩ := winner false ⟨_, hf.1⟩ (-v)
  have hx' := (rev_entry p x).mp hx
  have hh (e : Values ι × ℝ) (he : e ∈ deactivation p) : prefers false v e (1-x.1,x.2) := by
    have he' : (1-e.1,e.2) ∈ activation p := (rev_entry p _).mpr (by simpa using he)
    have hy := hmax _ he'
    have h1 := dot_rev v (1-e.1)
    rw [sub_sub_cancel] at h1
    simp only [prefers, payoff, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rw [dot_rev v x.1]
    exact ⟨by linarith [hy.1], fun eh => hy.2 (by linarith)⟩
  exact px.symm.trans (best_spec hx' hh).2.symm

private def pairEntry (x y : Values ι × ℝ) : Values ι × ℝ :=
  ((fun i => (x.1 i + 1 - y.1 i) / 2), (x.2 + y.2)/2)

private lemma pair_mem {M : Menu ι} {x y : Values ι × ℝ} (hx : x ∈ M) (hy : y ∈ M) :
    pairEntry x y ∈ symmetrize M :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩

private lemma split_pair {M : Menu ι} {e : Values ι × ℝ} (he : e ∈ symmetrize M) :
    ∃ x ∈ M, ∃ y ∈ M, pairEntry x y = e := by
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,rfl⟩

private lemma sym_valid {M : Menu ι} (h : ValidMenu M) : ValidMenu (symmetrize M) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have he : pairEntry (0, (0:ℝ)) (1, 0) = ((0 : Values ι),0) := by
      ext <;> simp [pairEntry]
    rw [← he]; exact pair_mem h.1.1 h.1.2
  · have he : pairEntry (1, (0:ℝ)) (0, 0) = ((1 : Values ι),0) := by
      ext <;> norm_num [pairEntry]
    rw [← he]; exact pair_mem h.1.2 h.1.1
  · intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ := split_pair he
    exact ⟨div_nonneg (add_nonneg (h.2 x hx).1 (h.2 y hy).1) (by norm_num), fun i => by
      obtain ⟨h1,h2⟩ := (h.2 x hx).2 i
      obtain ⟨h3,h4⟩ := (h.2 y hy).2 i
      simp only [pairEntry, Set.mem_Icc]
      constructor <;> linarith⟩

private lemma sym_reverse (M : Menu ι) : ReverseClosed (symmetrize M) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := split_pair he
  have heq : (1 - (pairEntry x y).1, (pairEntry x y).2) = pairEntry y x := by
    ext <;> simp [pairEntry] <;> ring
  rw [heq]; exact pair_mem hy hx

private lemma pair_util (v : Values ι) (x y : Values ι × ℝ) :
    payoff false v (pairEntry x y) = ((∑ i, v i) + payoff false v x + payoff false (-v) y) / 2 := by
  have he : (∑ i, v i * ((x.1 i + 1 - y.1 i)/2)) =
      ((∑ i, v i) + (∑ i, v i * x.1 i) + (∑ i, -v i * y.1 i)) / 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [payoff, Bool.false_eq_true, ↓reduceIte, pairEntry, dot, Pi.neg_apply, he]
  ring

private lemma paired_upper {M : Menu ι} (hm : ValidMenu M) (v : Values ι) :
    menuPayment true (symmetrize M) v ≤ (menuPayment false M v + menuPayment false M (-v))/2 := by
  obtain ⟨x,hx,_,px,bx⟩ := winner false ⟨_, hm.1.1⟩ v
  obtain ⟨y,hy,_,py,by'⟩ := winner false ⟨_, hm.1.1⟩ (-v)
  have hm' := sym_valid hm
  obtain ⟨e,he,_,pe,be⟩ := winner true ⟨_, hm'.1.1⟩ v
  rw [← pe, ← px, ← py]
  have hzero : 0 ≤ (x.2 + y.2)/2 := div_nonneg (add_nonneg (hm.2 x hx).1 (hm.2 y hy).1) (by norm_num)
  rcases le_or_gt e.2 0 with h | h
  · exact h.trans hzero
  have hbest : payoff false v (pairEntry x y) ≤ binaryValue v e.1 - e.2 :=
    le_trans (sub_le_sub_right (le_max_of_le_left (le_max_left _ _)) _) ((be _ (pair_mem hx hy)).1)
  have pairBound (z : Values ι × ℝ) (hz : z ∈ symmetrize M)
      (hu : payoff false v (pairEntry x y) ≤ payoff false v z) : z.2 ≤ (x.2 + y.2)/2 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := split_pair hz
    rw [pair_util, pair_util] at hu
    obtain ⟨h1, k1⟩ := bx a ha
    obtain ⟨h2, k2⟩ := by' b hb
    exact div_le_div_of_nonneg_right (add_le_add (k1 (by linarith)) (k2 (by linarith))) (by norm_num)
  have hor : binaryValue v e.1 = dot v e.1 ∨ binaryValue v e.1 = dot v (1-e.1) := by
    have hout : max (∑ i,v i) 0 ≤ binaryValue v e.1 - e.2 := by
      apply le_trans _ ((be _ hm'.1.1).1)
      change _ ≤ binaryValue v 0 - 0
      rw [sub_zero]; exact le_max_right _ _
    have hgt : max (∑ i,v i) 0 < binaryValue v e.1 := by linarith
    unfold binaryValue at hgt ⊢
    rw [max_eq_left (le_of_not_gt fun h' => by rw [max_eq_right h'.le] at hgt; exact hgt.false)]
    exact max_choice _ _
  rcases hor with hu | hu
  · rw [hu] at hbest; exact pairBound e he hbest
  · rw [hu] at hbest; exact pairBound (1 - e.1, e.2) (sym_reverse M e he) hbest

variable {k n : ℕ}

private lemma growth (hk : 1 ≤ k) : 1 < growthR k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold growthR; linarith [one_div_pos.mpr hp]

private lemma largeA (hk : 1 ≤ k) : 2 < baseA k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : 2 < Real.exp 1) (Real.exp_le_exp.mpr hk')

private lemma largeB (hk : 1 ≤ k) : 2 * baseA k < baseB k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : baseB k = baseA k * Real.exp 1 := by
    rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
      show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp, Real.exp_add]
  rw [he, mul_comm 2]
  exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)

private lemma sigma_bounds (hk : 1 ≤ k) : 1/2 ≤ sigma k ∧ sigma k < 1 := by
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  rw [sigma, le_div_iff₀ hb, div_lt_one hb]
  constructor <;> linarith [largeA hk, largeB hk]

private lemma omega_ge (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ n) : 1 ≤ omega k n i := by
  have hg := growth hk
  have h : ⌈(i:ℝ)/growthR k⌉ ≤ (n:ℤ) := by
    apply Int.ceil_le.mpr
    rw [Int.cast_natCast]
    exact (div_le_self (Nat.cast_nonneg _) hg.le).trans (by exact_mod_cast hi)
  have he : (⌈(i:ℝ)/growthR k⌉ : ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  unfold omega; linarith

private lemma omega_step (hk : 1 ≤ k) {i : ℕ} (hi : i < n) :
    omega k n i ≤ 2 * omega k n (i+1) := by
  have hg := growth hk
  have h : ((i+1:ℕ):ℝ)/growthR k ≤ (i:ℝ)/growthR k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add le_rfl (div_le_self zero_le_one hg.le)
  have he := Int.ceil_mono h
  rw [Int.ceil_add_one] at he
  have ht := (Int.cast_le (R := ℝ)).mpr he
  rw [Int.cast_add, Int.cast_one] at ht
  have hpos := omega_ge hk hi (n := n)
  unfold omega at *
  linarith

private lemma mass_positive (hk : 1 ≤ k) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ n) : 0 ≤ massX k n i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ho (j : ℕ) (hj : j ≤ n) : 0 < omega k n j := by linarith [omega_ge hk hj]
  rw [massX]
  split_ifs with hlt
  · rw [sub_nonneg, survivalX, survivalX, pow_succ]
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos ha _) (ho _ hi))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((omega_step hk hlt).trans
      (mul_le_mul_of_nonneg_right (largeA hk).le (ho (i+1) hlt).le)) (pow_nonneg ha.le _)
  · exact div_nonneg (by positivity) (mul_nonneg (pow_nonneg ha.le _) (ho n le_rfl).le)

private lemma mass_tail {i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.Icc i n, massX k n j = survivalX k n i := by
  rw [← Finset.sum_Ico_add_eq_sum_Icc hi]
  have he : (∑ j ∈ Finset.Ico i n, massX k n j) = survivalX k n i - survivalX k n n := by
    have ht := Finset.sum_Ico_sub (fun j => - survivalX k n j) hi
    simp only [neg_sub_neg] at ht
    rw [← ht]
    exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Ico.mp hj).2
  rw [he, massX, if_neg (lt_irrefl n)]
  ring

private lemma mass_one (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, massX k n j = 1 := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg : 0 < growthR k := by linarith [growth hk]
  have hc : ⌈1 / growthR k⌉ = 1 := by
    have h1 := Int.ceil_pos.mpr (one_div_pos.mpr hg)
    have h2 : ⌈1 / growthR k⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using div_le_self zero_le_one (growth hk).le)
    omega
  rw [mass_tail hn, survivalX, omega, Nat.cast_one, hc, Int.cast_one, sub_add_cancel, pow_one]
  exact div_self (by positivity)

private lemma uniform_tail {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (∑ _ ∈ Finset.Icc i n, 1 / (n:ℝ)) = (n-i+1 : ℝ)/n := by
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma finite_atoms (n : ℕ) (a : ℝ) (w : ℕ → ℝ) (ha : 0 < a)
    (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hs : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    PositiveFiniteLaw (∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (w i) • Measure.dirac (a ^ i)) := by
  classical
  let U := (Finset.Icc 1 n).image (fun i => a ^ i)
  refine ⟨⟨?_⟩, U, ?_, ?_⟩
  · rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw, hs, ENNReal.ofReal_one]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact pow_pos ha _
  · rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hx : a ^ i ∈ U := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem
      (show a^i ∉ (↑U : Set ℝ)ᶜ from not_not.mpr hx), smul_zero]

private lemma lawX (hk : 1 ≤ k) (hn : 1 ≤ n) : PositiveFiniteLaw (familyX k n) :=
  finite_atoms n (baseA k) (massX k n) (Real.exp_pos _) (fun _ hi =>
    mass_positive hk hn (Finset.mem_Icc.mp hi).2) (mass_one hk hn)

private lemma lawY (hk : 1 ≤ k) (hn : 1 ≤ n) : PositiveFiniteLaw (familyY k n) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  apply finite_atoms n (baseB k) (fun _ => 1 / (n:ℝ)) (by linarith [largeA hk, largeB hk])
    (fun _ _ => by positivity)
  rw [uniform_tail le_rfl hn, Nat.cast_one, sub_add_cancel, div_self hn0.ne']

private lemma fam_probs {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y] :
    ∀ i, IsProbabilityMeasure (oppositeLaw X Y i) := by
  intro i
  unfold oppositeLaw
  split
  · infer_instance
  · exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma cutoff (a p : ℝ) (ha : 1 < a) (hn : 1 ≤ n) (hp : p ≤ a^n) :
    ∃ i ∈ Finset.Icc 1 n, p ≤ a^i ∧ (∀ j ∈ Finset.Icc 1 n, p ≤ a^j ↔ i ≤ j) := by
  let S := (Finset.Icc 1 n).filter (fun i => p ≤ a^i)
  have h : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hp⟩
  obtain ⟨i, hi, hm⟩ := S.exists_min_image id ⟨_, h⟩
  obtain ⟨hin, hip⟩ := Finset.mem_filter.mp hi
  exact ⟨i, hin, hip, fun j hj => ⟨fun h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩),
    fun h => hip.trans (pow_le_pow_right₀ ha.le h)⟩⟩

private lemma atoms_tail {a p : ℝ} (w : ℕ → ℝ) (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    {i : ℕ} (hi : 1 ≤ i) (h : ∀ j ∈ Finset.Icc 1 n, p ≤ a^j ↔ i ≤ j) :
    (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j)) (Set.Ici p) =
      ENNReal.ofReal (∑ j ∈ Finset.Icc i n, w j) := by
  have hs : Finset.Icc i n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc hi le_rfl
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun j hj => hw j (hs hj))]
  symm
  refine Finset.sum_subset_zero_on_sdiff hs ?_ ?_
  · intro j hj
    obtain ⟨hj, hno⟩ := Finset.mem_sdiff.mp hj
    have hn : a^j ∉ Set.Ici p := fun hp => hno (Finset.mem_Icc.mpr
      ⟨(h j hj).mp hp,(Finset.mem_Icc.mp hj).2⟩)
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hn, smul_zero]
  · intro j hj
    have hp : a^j ∈ Set.Ici p := (h j (hs hj)).mpr (Finset.mem_Icc.mp hj).1
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem hp, smul_eq_mul, mul_one]

private lemma atoms_zero {a p : ℝ} (w : ℕ → ℝ) (ha : 1 < a) (hp : a^n < p) :
    (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j)) (Set.Ici p) = 0 := by
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h : a^j ∉ Set.Ici p := not_le.mpr ((pow_le_pow_right₀ ha.le (Finset.mem_Icc.mp hj).2).trans_lt hp)
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h, smul_zero]

private lemma Bexp (hk : 1 ≤ k) : baseB k = Real.exp ((k:ℝ)+1) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
    show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp]

private lemma exponent_order (hk : 1 ≤ k) (i j : ℕ) (h : baseA k ^ i ≤ baseB k ^ j) :
    ⌈(i:ℝ)/growthR k⌉ ≤ (j:ℤ) := by
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hg : 0 < growthR k := by linarith [growth hk]
  rw [Int.ceil_le, Int.cast_natCast, div_le_iff₀ hg, mul_comm]
  by_contra! hn
  rw [baseB, ← Real.rpow_mul_natCast (zero_le_one.trans ha.le), ← Real.rpow_natCast] at h
  exact (Real.rpow_lt_rpow_of_exponent_lt ha hn).not_ge h

private lemma exponent_gap (hk : 1 ≤ k) (i j : ℕ) (h : (j:ℤ) < ⌈(i:ℝ)/growthR k⌉) :
    2 * baseB k ^ j ≤ baseA k ^ i := by
  have he : baseB k ^ j < baseA k ^ i := lt_of_not_ge fun e => h.not_ge (exponent_order hk _ _ e)
  rw [Bexp hk, baseA, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp] at he
  have hnat : j * (k+1) < i*k := by exact_mod_cast he
  have hgap : (1:ℝ) + (j:ℝ)*(k+1) ≤ (i:ℝ)*k := by
    exact_mod_cast (show 1+j*(k+1) ≤ i*k by omega)
  rw [Bexp hk, baseA, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply le_trans _ (Real.exp_le_exp.mpr hgap)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

private lemma reserve_bound (h : FamilyParameters k n) (p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) ≤ ENNReal.ofReal (baseA k) := by
  have hk := h.1
  have hn := h.2.1
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hb : 1 < baseB k := by linarith [largeA hk, largeB hk]
  have ha0 : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases le_or_gt p (baseA k ^ n) with hpx | hpx
  case inr =>
    rw [familyX, atoms_zero _ ha hpx, mul_zero, zero_mul]; exact bot_le
  rcases le_or_gt p (baseB k ^ n) with hpy | hpy
  case inr =>
    rw [familyY, atoms_zero _ hb hpy, mul_zero]; exact bot_le
  obtain ⟨i,hi,hip,hci⟩ := cutoff _ _ ha hn hpx
  obtain ⟨j,hj,hjp,hcj⟩ := cutoff _ _ hb hn hpy
  obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1,hjn⟩ := Finset.mem_Icc.mp hj
  have h1 : ⌈(i:ℝ)/growthR k⌉ ≤ (j:ℤ)+1 := by
    by_cases h : i = 1
    · subst i
      have h1 : ⌈((1:ℕ):ℝ)/growthR k⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using div_le_self zero_le_one (growth hk).le)
      omega
    have hlow : baseA k ^ (i-1) < p := by
      by_contra! e
      have := (hci (i-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).mp e
      omega
    have hv : baseA k ^ i ≤ baseB k ^ (j+1) := by
      rw [show i = i-1+1 from (Nat.sub_add_cancel hi1).symm, pow_succ, pow_succ]
      exact mul_le_mul (hlow.le.trans hjp) (by linarith [largeB hk]) ha0.le (pow_nonneg (by linarith) _)
    simpa using exponent_order hk i (j+1) hv
  have ho := omega_ge hk hin
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have hmass : p * ((n:ℝ)-j+1) ≤ baseA k ^ i * omega k n i := by
    rcases le_or_gt (⌈(i:ℝ)/growthR k⌉) (j:ℤ) with hc | hc
    · have hcast := (Int.cast_le (R := ℝ)).mpr hc
      rw [Int.cast_natCast] at hcast
      exact mul_le_mul hip (by unfold omega; linarith) (by linarith) (pow_pos ha0 _).le
    have hcast := (Int.cast_le (R := ℝ)).mpr h1
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hcast
    have hw : (n:ℝ)-j+1 ≤ 2*omega k n i := by unfold omega at *; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hw hp)
    rw [← mul_assoc, mul_comm p]
    exact mul_le_mul_of_nonneg_right (by linarith [exponent_gap hk i j hc]) (by linarith)
  have hr : 0 < omega k n i := by linarith
  have hxp : 0 ≤ survivalX k n i := div_nonneg (by positivity) (by positivity)
  rw [familyX, familyY, atoms_tail _ (fun _ ht => mass_positive hk hn (Finset.mem_Icc.mp ht).2) hi1 hci,
    atoms_tail _ (fun _ _ => by positivity) hj1 hcj, mass_tail hin, uniform_tail hj1 hjn,
    ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (mul_nonneg hp hxp)]
  apply ENNReal.ofReal_le_ofReal
  rw [survivalX]
  field_simp
  linarith

private def good (p : ℝ) := {v : Values (Fin 2) | p ≤ v 0 ∧ p ≤ -v 1}

private lemma good_meas (p : ℝ) : MeasurableSet (good p) := by unfold good; measurability

private def payAt (p : ℝ) (v : Values (Fin 2)) := (good p).indicator (fun _ => ENNReal.ofReal p) v

private lemma unit_pay (p : Values (Fin 2)) (hp : ∀ i, 0 ≤ p i) (v : Values (Fin 2))
    (h0 : 0 ≤ v 0) (h1 : v 1 ≤ 0) :
    ENNReal.ofReal (menuPayment false (activation p) v) ≤ payAt (p 0) v ∧
    ENNReal.ofReal (menuPayment false (deactivation p) v) ≤ payAt (p 1) v := by
  classical
  have only (M : Menu (Fin 2)) (hf : HasFree M) (c : ℝ)
      (hmem : ∀ e ∈ M, 0 < e.2 → e.1 0 ∈ ({0,1} : Set ℝ) ∧ e.1 1 ∈ ({0,1} : Set ℝ) ∧
        (e.1 0 = 1 → e.1 1 = 0 → e.2 = c)) :
      ENNReal.ofReal (menuPayment false M v) ≤ payAt c v := by
    obtain ⟨e,he,_,hp',hb⟩ := winner false ⟨_,hf.1⟩ v
    rw [← hp']
    rcases le_or_gt e.2 0 with hn | hn
    · rw [ENNReal.ofReal_of_nonpos hn]; exact bot_le
    have hz := (hb _ hf.1).1
    have ho := (hb _ hf.2).1
    simp [payoff, dot, Fin.sum_univ_two] at hz ho
    obtain ⟨ha,hb',hc⟩ := hmem e he hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb'
    have he0 : e.1 0 = 1 := by
      rcases ha with a | a
      · rcases hb' with b | b <;> rw [a,b] at hz <;> linarith
      exact a
    have he1 : e.1 1 = 0 := by
      rcases hb' with b | b
      · exact b
      rw [he0,b] at ho; linarith
    rw [he0,he1,hc he0 he1] at hz ho
    rw [hc he0 he1, payAt, Set.indicator_of_mem (show v ∈ good c from ⟨by linarith,by linarith⟩)]
  constructor
  · apply only _ (valid_activation hp).1
    intro e he hn
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · by_cases h : 0 ∈ T <;> by_cases h' : 1 ∈ T <;> simp [h,h']
      have ht : T = {0} := by ext i; fin_cases i <;> simp_all
      rw [ht]; simp
    · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim
  · apply only _ (deact_free p)
    intro e he hn
    rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · by_cases h : 0 ∈ T <;> by_cases h' : 1 ∈ T <;> simp [h,h']
      have ht : T = {0} := by ext i; fin_cases i <;> simp_all
      rw [ht]; simp
    · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim

private lemma two_good {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y] (p : ℝ) :
    productLaw (oppositeLaw X Y) (good p) = X (Set.Ici p) * Y (Set.Ici p) := by
  have := fam_probs (X := X) (Y := Y)
  let B (i : Fin 2) := if i = 0 then Set.Ici p else Set.Iic (-p)
  have h : good p = Set.univ.pi B := by
    ext v
    simp [Set.mem_pi, good, B, Fin.forall_fin_two]
    intro; constructor <;> intro <;> linarith
  rw [h, productLaw, Measure.pi_pi, Fin.prod_univ_two]
  have he : (fun y : ℝ => -y) ⁻¹' Set.Iic (-p) = Set.Ici p := by ext; simp
  simp only [oppositeLaw, B, show (1:Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, he]

private lemma nonneg_ae {X : Measure ℝ} (hx : PositiveFiniteLaw X) : ∀ᵐ x ∂X, 0 ≤ x := by
  obtain ⟨_,A,hA,h0⟩ := hx
  filter_upwards [show ∀ᵐ x ∂X, x ∈ (A : Set ℝ) from mem_ae_iff.mpr h0] with x hx
  exact (hA _ hx).le

private lemma benchmark_eq {X Y : Measure ℝ} (hx : PositiveFiniteLaw X) (hy : PositiveFiniteLaw Y)
    (a : ℝ≥0∞) (hub : ∀ p : ℝ, 0 ≤ p → ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) ≤ a)
    (ht : ∃ p : ℝ, 0 ≤ p ∧ ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) = a) :
    benchmark (productLaw (oppositeLaw X Y)) = a ∧ benchmarkSym (productLaw (oppositeLaw X Y)) = a := by
  classical
  have := hx.1
  have := hy.1
  have := fam_probs (X := X) (Y := Y)
  let F := productLaw (oppositeLaw X Y)
  have hae : ∀ᵐ v ∂F, 0 ≤ v 0 ∧ v 1 ≤ 0 := by
    apply Filter.Eventually.and
    · apply (Measure.quasiMeasurePreserving_eval (oppositeLaw X Y) 0).ae
      simpa [oppositeLaw] using nonneg_ae hx
    · refine (Measure.quasiMeasurePreserving_eval (oppositeLaw X Y) 1).ae
        (show ∀ᵐ x ∂oppositeLaw X Y 1, x ≤ 0 from ?_)
      simp only [oppositeLaw, show (1:Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact ae_map_iff (by fun_prop) measurableSet_Iic |>.mpr ((nonneg_ae hy).mono (fun x hx => neg_nonpos.mpr hx))
  have valid (p : ℝ) (hp : 0 ≤ p) : (∫⁻ v, payAt p v ∂F) ≤ a := by
    unfold payAt F
    rw [lintegral_indicator_const (good_meas p), two_good, ← mul_assoc]
    exact hub p hp
  have full (p : ℝ) : F {v | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} = X (Set.Ici p) * Y (Set.Ici p) := by
    rw [← two_good]
    apply measure_congr
    filter_upwards [hae] with v hv
    apply propext
    change (p ≤ positiveTotal v ∧ p ≤ negativeTotal v) ↔ p ≤ v 0 ∧ p ≤ -v 1
    simp [positiveTotal, negativeTotal, Fin.sum_univ_two, max_eq_left hv.1,
      max_eq_right hv.2, max_eq_left (neg_nonneg.mpr hv.2), max_eq_right (neg_nonpos.mpr hv.1)]
  have hf : fullRev F = a := by
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun hp => ?_
      rw [full, ← mul_assoc]; exact hub p hp
    obtain ⟨p,hp,h⟩ := ht
    refine le_iSup_of_le p (le_iSup_of_le hp ?_)
    rw [full, ← mul_assoc, h]
  have hp : sRevPlus F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    exact le_trans (lintegral_mono_ae (hae.mono fun v hv => (unit_pay p h v hv.1 hv.2).1)) (valid _ (h 0))
  have hn : sRevMinus F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    exact le_trans (lintegral_mono_ae (hae.mono fun v hv => (unit_pay p h v hv.1 hv.2).2)) (valid _ (h 1))
  have hs : sRevSym F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    calc
      _ ≤ ∫⁻ v, (payAt (p 0) v + payAt (p 1) v) * (2:ℝ≥0∞)⁻¹ ∂F := by
        apply lintegral_mono_ae
        filter_upwards [hae] with v hv
        obtain ⟨ha,hb⟩ := unit_pay p h v hv.1 hv.2
        apply le_trans (ENNReal.ofReal_le_ofReal (paired_upper (valid_activation h) v))
        rw [deact_payment, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
        norm_num only [ENNReal.ofReal_ofNat, div_eq_mul_inv]
        exact mul_le_mul_left (le_trans ENNReal.ofReal_add_le (add_le_add ha hb)) _
      _ ≤ a := by
        have hm : Measurable (payAt (p 0)) := measurable_const.indicator (good_meas _)
        rw [lintegral_mul_const' _ _ (by finiteness), lintegral_add_left hm, ← div_eq_mul_inv,
          ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact add_le_add (valid _ (h 0)) (valid _ (h 1))
  change benchmark F = a ∧ benchmarkSym F = a
  rw [benchmark, benchmarkSym, sRevBoth, hf, max_eq_right (max_le hp hn), max_eq_right hs]
  exact ⟨rfl,rfl⟩

theorem solution (k n : ℕ) (h : FamilyParameters k n) :
    PositiveFiniteLaw (familyX k n) ∧ PositiveFiniteLaw (familyY k n) ∧
    (∀ i ∈ Finset.Icc 1 n, 0 ≤ massX k n i) ∧
    (∑ i ∈ Finset.Icc 1 n, massX k n i) = 1 ∧
    (∀ p : ℝ, 0 ≤ p →
      ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) ≤ ENNReal.ofReal (baseA k)) ∧
    (∃ p : ℝ, 0 ≤ p ∧
      ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) = ENNReal.ofReal (baseA k)) ∧
    benchmark (familyLaw k n) = ENNReal.ofReal (baseA k) ∧
    benchmarkSym (familyLaw k n) = ENNReal.ofReal (baseA k) := by
  have hk := h.1
  have hn := h.2.1
  have hx := lawX hk hn
  have hy := lawY hk hn
  have ht : ∃ p : ℝ, 0 ≤ p ∧ ENNReal.ofReal p * familyX k n (Set.Ici p) *
      familyY k n (Set.Ici p) = ENNReal.ofReal (baseA k) := by
    have ha := largeA hk
    have hb := largeB hk
    refine ⟨baseA k, by linarith, ?_⟩
    have hu {a : ℝ} (ha' : baseA k ≤ a) (w : ℕ → ℝ)
        (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hs : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
        (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j))
          (Set.Ici (baseA k)) = 1 := by
      rw [atoms_tail w hw (i := 1) le_rfl ?_, hs, ENNReal.ofReal_one]
      intro j hj
      refine ⟨fun _ => (Finset.mem_Icc.mp hj).1, fun h1 => ha'.trans ?_⟩
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ a) h1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [familyX, familyY, hu le_rfl _ (fun _ hi => mass_positive hk hn (Finset.mem_Icc.mp hi).2)
      (mass_one hk hn), hu (by linarith : baseA k ≤ baseB k) _ (fun _ _ => by positivity)
      (by rw [uniform_tail le_rfl hn, Nat.cast_one, sub_add_cancel, div_self hn0.ne']), mul_one, mul_one]
  exact ⟨hx,hy,fun _ hi => mass_positive hk hn (Finset.mem_Icc.mp hi).2,mass_one hk hn,
    reserve_bound h,ht,benchmark_eq hx hy _ (reserve_bound h) ht⟩
