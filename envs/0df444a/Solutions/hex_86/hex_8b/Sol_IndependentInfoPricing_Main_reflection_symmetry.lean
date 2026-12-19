-- Prove2me | solution 1 for IndependentInfoPricing.Main.reflection_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:50.234489+00:00
-- url     : https://prove2.me/submissions/35c4127d-c96f-484f-97d9-0d38d140da7c

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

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

private lemma menu_meas (b : Bool) {M : Menu ι} (hm : M.Nonempty) : Measurable (menuPayment b M) := by
  obtain ⟨d, hd, h⟩ := select_best b M hm
  have he : menuPayment b M = fun v => (d v).2 := funext fun v => (best_spec (h v).1 (h v).2).2
  rw [he]; exact hd.snd

private lemma binary_neg (v x : Values ι) : binaryValue (-v) x = binaryValue v x - ∑ i, v i := by
  have he := dot_rev v x
  have he' := dot_rev v (1-x)
  rw [sub_sub_cancel] at he'
  rw [binaryValue, binaryValue, ← max_sub_sub_right, ← max_sub_sub_right, ← max_sub_sub_right]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, sub_self, zero_sub]
  rw [max_comm (dot v x - ∑ i, v i), max_comm 0, show dot v (1-x) - ∑ i,v i = dot (-v) x by linarith,
    show dot v x - ∑ i, v i = dot (-v) (1-x) by linarith]

private lemma binary_payment_neg {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    menuPayment true M (-v) = menuPayment true M v := by
  obtain ⟨x,hx,_,px,hmax⟩ := winner true hm v
  have h (e : Values ι × ℝ) (he : e ∈ M) : prefers true (-v) e x := by
    have hy := hmax _ he
    simp only [prefers, payoff, ↓reduceIte] at hy ⊢
    rw [binary_neg, binary_neg]
    exact ⟨by linarith [hy.1], fun eq => hy.2 (by linarith)⟩
  exact (best_spec hx h).2.trans px

private lemma mech_inv (m : DirectMechanism ι) : reflectMechanism (reflectMechanism m) = m := by
  cases m; simp [reflectMechanism]

private lemma reflect_ok {T : Set (Values ι)} {m : DirectMechanism ι} (h : RelaxedOn T m) :
    RelaxedOn (reflectDomain T) (reflectMechanism m) := by
  let r : reflectDomain T → T := fun v => ⟨-v.val,v.property⟩
  have hr : Measurable r := measurable_subtype_coe.neg.subtype_mk
  refine ⟨⟨measurable_const.sub (h.1.1.comp hr), h.1.2.1.comp hr, ?_⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨hp, hx⟩ := h.1.2.2 (-v) hv
    refine ⟨hp, fun i => ?_⟩
    simp only [reflectMechanism, Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [(hx i).1,(hx i).2]
  · intro v hv w hw
    simp only [reflectMechanism, dot_rev]
    linarith [h.2.1 (-v) hv (-w) hw]
  · intro v hv
    have hu := h.2.2 (-v) hv
    simp only [outside, Pi.neg_apply, Finset.sum_neg_distrib, max_le_iff] at hu
    simp only [outside, reflectMechanism, dot_rev, max_le_iff]
    constructor <;> linarith [hu.1, hu.2]

private lemma rev_opt (F : Measure (Values ι)) :
    optRel (Measure.map (fun x => -x) F) = optRel F := by
  have ht {m : DirectMechanism ι} (h : RelaxedOn Set.univ m) :
      RelaxedOn Set.univ (reflectMechanism m) := reflect_ok h
  have he {m : DirectMechanism ι} (h : RelaxedOn Set.univ m) :
      revenue (Measure.map (fun x => -x) F) m = revenue F (reflectMechanism m) := by
    have hp : Measurable m.price := h.1.2.1.comp (measurable_id.subtype_mk (h := fun _ => Set.mem_univ _))
    rw [revenue, lintegral_map hp.ennreal_ofReal (by fun_prop)]
    rfl
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => ?_
    rw [he hm]
    exact le_iSup_of_le _ (le_iSup_of_le (ht hm) le_rfl)
  · refine iSup_le fun m => iSup_le fun hm => ?_
    refine le_iSup_of_le _ (le_iSup_of_le (ht hm) ?_)
    rw [he (ht hm), mech_inv]

theorem solution {Q : ℕ} (T : Set (Values (Fin Q)))
    (m : DirectMechanism (Fin Q)) (F : Marginals (Fin Q)) (hF : ProbabilityMarginals F) :
    (RelaxedOn T m ↔ RelaxedOn (reflectDomain T) (reflectMechanism m)) ∧
    reflectMechanism (reflectMechanism m) = m ∧
    (∀ v, (reflectMechanism m).price (-v) = m.price v) ∧
    optRel (productLaw (reflectedMarginals F)) = optRel (productLaw F) ∧
    sRevPlus (productLaw (reflectedMarginals F)) = sRevMinus (productLaw F) ∧
    sRevMinus (productLaw (reflectedMarginals F)) = sRevPlus (productLaw F) ∧
    fullRev (productLaw (reflectedMarginals F)) = fullRev (productLaw F) ∧
    benchmark (productLaw (reflectedMarginals F)) = benchmark (productLaw F) ∧
    benchmarkSym (productLaw (reflectedMarginals F)) = benchmarkSym (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have ht : reflectDomain (reflectDomain T) = T := by ext; simp [reflectDomain]
  have hm : RelaxedOn T m ↔ RelaxedOn (reflectDomain T) (reflectMechanism m) := by
    refine ⟨reflect_ok, fun h => ?_⟩
    simpa only [ht, mech_inv] using reflect_ok h
  have map : productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
    exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm
  have hp : sRevPlus (productLaw (reflectedMarginals F)) = sRevMinus (productLaw F) := by
    rw [map, sRevPlus, sRevMinus]
    refine iSup_congr fun p => iSup_congr fun h => ?_
    rw [menuRevenue, lintegral_map (menu_meas false ⟨_, (valid_activation h).1.1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [deact_payment]; rfl
  have hn : sRevMinus (productLaw (reflectedMarginals F)) = sRevPlus (productLaw F) := by
    rw [map, sRevPlus, sRevMinus]
    refine iSup_congr fun p => iSup_congr fun h => ?_
    rw [menuRevenue, lintegral_map (menu_meas false ⟨_, (deact_free p).1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [← deact_payment, neg_neg]; rfl
  have hf : fullRev (productLaw (reflectedMarginals F)) = fullRev (productLaw F) := by
    rw [map, fullRev, fullRev]
    refine iSup_congr fun p => iSup_congr fun _ => ?_
    rw [Measure.map_apply (by fun_prop) (by unfold positiveTotal negativeTotal; measurability)]
    congr 2
    ext v; simp [positiveTotal, negativeTotal, and_comm]
  have hs : sRevSym (productLaw (reflectedMarginals F)) = sRevSym (productLaw F) := by
    rw [map, sRevSym, sRevSym]
    refine iSup_congr fun p => iSup_congr fun _ => ?_
    have h : (symmetrize (activation p)).Nonempty := by
      classical
      simp [symmetrize, activation]
    rw [menuRevenue, lintegral_map (menu_meas true h).ennreal_ofReal (by fun_prop)]
    simp_rw [binary_payment_neg h]; rfl
  exact ⟨hm, mech_inv m, fun v => by simp [reflectMechanism], by rw [map, rev_opt], hp, hn, hf,
    by rw [benchmark, benchmark, sRevBoth, sRevBoth, hp, hn, hf, max_comm (sRevMinus _)],
    by rw [benchmarkSym, benchmarkSym, hs, hf]⟩
