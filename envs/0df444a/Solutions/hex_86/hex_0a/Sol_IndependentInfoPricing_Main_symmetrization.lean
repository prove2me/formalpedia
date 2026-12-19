-- Prove2me | solution 1 for IndependentInfoPricing.Main.symmetrization
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:48.101487+00:00
-- url     : https://prove2.me/submissions/bc1e9b22-a0a9-407d-865d-be24df4bd8f7

import Definitions.hex_5e.hex_d0.Def_IndependentInfoPricing_Main_Menus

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

private lemma menu_implementation {M : Menu ι} (hm : ValidMenu M) : ImplementsMenu M := by
  obtain ⟨d, hd, h⟩ := select_best true M ⟨_, hm.1.1⟩
  refine ⟨⟨fun v => (d v).1, fun v => (d v).2⟩, ⟨⟨hd.fst.comp measurable_subtype_coe,
    hd.snd.comp measurable_subtype_coe, fun v _ => hm.2 _ (h v).1⟩, ?_, ?_⟩, ?_⟩
  · intro v _
    apply le_trans _ ((h v).2 _ hm.1.1).1
    change outside v ≤ binaryValue v 0 - 0
    rw [sub_zero, outside, max_comm]
    exact le_max_right _ _
  · intro v _ w _
    exact ((h v).2 _ (h w).1).1
  · intro v
    obtain ⟨hv, hp⟩ := best_spec (h v).1 (h v).2
    exact ⟨(h v).1, hv.symm, hp.symm⟩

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

private lemma true_upper {M : Menu ι} (hm : ValidMenu M) (hr : ReverseClosed M)
    (v : Values ι) (e : Values ι × ℝ) (he : e ∈ M) : payoff true v e ≤ menuValue false M v := by
  obtain ⟨d, _, hd, _, hmax⟩ := winner false ⟨_, hm.1.1⟩ v
  have hu (x : Values ι × ℝ) (hx : x ∈ M) : dot v x.1 - x.2 ≤ menuValue false M v :=
    ((hmax x hx).1).trans hd.le
  have h0 := hu _ hm.1.1
  have h1 := hu _ hm.1.2
  simp [dot] at h0 h1
  change binaryValue v e.1 - e.2 ≤ _
  rw [sub_le_iff_le_add]
  exact max_le (max_le (sub_le_iff_le_add.mp (hu _ he)) (sub_le_iff_le_add.mp (hu _ (hr e he))))
    ((max_le h1 h0).trans (le_add_of_nonneg_right (hm.2 e he).1))

private lemma sym_payments {M : Menu ι} (h : ValidMenu M) (v : Values ι) :
    menuValue false (symmetrize M) v =
      ((∑ i, v i) + menuValue false M v + menuValue false M (-v)) / 2 ∧
    menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v ∧
    menuPayment false M v / 2 ≤ menuPayment true (symmetrize M) v := by
  obtain ⟨x,hx,ux,px,bx⟩ := winner false ⟨_, h.1.1⟩ v
  obtain ⟨y,hy,uy,_,by'⟩ := winner false ⟨_, h.1.1⟩ (-v)
  have hv := sym_valid h
  obtain ⟨z,hz,uz,pz,bz⟩ := winner false ⟨_, hv.1.1⟩ v
  have hu : menuValue false (symmetrize M) v = payoff false v (pairEntry x y) := by
    refine le_antisymm (uz.ge.trans ?_) (((bz _ (pair_mem hx hy)).1).trans uz.le)
    obtain ⟨a,ha,b,hb,rfl⟩ := split_pair hz
    rw [pair_util, pair_util]
    linarith [(bx _ ha).1, (by' _ hb).1]
  have hp : menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v := by
    rw [← pz, ← px]
    refine le_trans ?_ ((bz _ (pair_mem hx hy)).2 (hu.symm.trans uz.symm))
    simp only [pairEntry]; linarith [(h.2 y hy).1]
  refine ⟨by rw [hu, pair_util, ux, uy], hp, hp.trans ?_⟩
  obtain ⟨w,hw,_,pw,bw⟩ := winner true ⟨_, hv.1.1⟩ v
  rw [← pz, ← pw]
  apply (bw _ hz).2
  refine le_antisymm (bw _ hz).1 ((true_upper hv (sym_reverse M) v w hw).trans (uz.ge.trans ?_))
  change dot v z.1 - z.2 ≤ binaryValue v z.1 - z.2
  exact sub_le_sub_right (le_max_of_le_left (le_max_left _ _)) _

theorem solution {Q : ℕ} (M : Menu (Fin Q)) (hM : ValidMenu M)
    (F : Measure (Values (Fin Q))) [IsProbabilityMeasure F] :
    ValidMenu (symmetrize M) ∧ ReverseClosed (symmetrize M) ∧ ImplementsMenu (symmetrize M) ∧
    (∀ v, menuValue false (symmetrize M) v =
      ((∑ i, v i) + menuValue false M v + menuValue false M (-v)) / 2 ∧
      menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v) ∧
    (1 / 2 : ℝ≥0∞) * menuRevenue false F M ≤ menuRevenue true F (symmetrize M) := by
  exact ⟨sym_valid hM, sym_reverse M, menu_implementation (sym_valid hM),
    fun v => ⟨(sym_payments hM v).1, (sym_payments hM v).2.1⟩, by
      rw [menuRevenue, menuRevenue, ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_mono
      intro v
      have h := ENNReal.ofReal_le_ofReal (sym_payments hM v).2.2
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at h
      norm_num [div_eq_mul_inv, mul_comm] at h ⊢
      exact h⟩
