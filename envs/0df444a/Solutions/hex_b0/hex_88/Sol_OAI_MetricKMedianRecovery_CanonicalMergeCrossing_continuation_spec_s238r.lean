-- Prove2me | solution 1 for OAI.MetricKMedianRecovery.CanonicalMergeCrossing.continuation_spec_s238r
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T11:36:14.066479+00:00
-- url     : https://prove2.me/submissions/99e34161-c1c6-4737-93d8-29cff714d3e1

import Mathlib
import Definitions.hex_bb.hex_0d.Def_Q238L020
import Theorems.hex_d0.hex_6c.Thm_OAI_MetricKMedianRecovery_RationalLinearFeasibility_storedForms_sound_s238r
import Theorems.hex_5b.hex_53.Thm_OAI_MetricKMedianRecovery_RationalPhase_complete_spec_s238r

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_Form
attribute [-simp] _root_.OAI.MetricKMedianRecovery.RationalOpenability.bid_eval _root_.OAI.MetricKMedianRecovery.RationalOpenability.slack_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.RationalLinearFeasibility

namespace Form
variable {V I : Type*} [Fintype V]

lemma realEval_cast (f : Form V) (x : V → ℚ) : f.realEval (fun v => (x v:ℝ)) = (f.eval x:ℝ) := by
  simp [realEval,eval]

end Form

end MetricKMedianRecovery.RationalLinearFeasibility

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Strictness_LinearPayment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.OpenabilityLinearization
variable {D X : Type*} [Fintype D] [PseudoMetricSpace X]

lemma near_bid_nonnegative (v z d tau : ℝ) (hv : 0 < v) (hv1 : v < 1/6)
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hnear : d ≤ v*z) (htau : z ≤ tau) :
    0 ≤ tau-(1-3*v)*d := by
  have ht : 0 ≤ 1-3*v := by linarith
  have ht1 : 1-3*v ≤ 1 := by linarith
  have hd1 : d ≤ z := hnear.trans (by nlinarith)
  have hm : (1-3*v)*d ≤ d := by nlinarith
  linarith

lemma payment_eq_linear (loc : D → X) (W : Finset X) (v z : ℝ) (i : X) (tau : D → ℝ)
    (hv : 0 < v) (hv1 : v < 1/6) (hz : 0 ≤ z)
    (hb : admissibleBids loc (1-3*v) (1+v^2) v z W i tau) :
    openingPayment loc (1-3*v) z W i tau = linearPayment loc (1-3*v) v z W i tau := by
  classical
  unfold openingPayment linearPayment
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : activeAt loc (1-3*v) z W j
  · simp only [ite_eq_left ha]
    by_cases hn : dist i (loc j) ≤ v*z
    · rw [ite_eq_left hn,max_eq_left (near_bid_nonnegative v z _ _ hv hv1 hz dist_nonneg hn (hb j ha).1)]
    · rw [ite_eq_right hn,(hb j ha).2.2.2 (lt_of_not_ge hn)]
  · simp only [ite_eq_right ha]

lemma dual_eq (loc : D → X) (t z : ℝ) (W : Finset X) (i₀ : X) (tau : D → ℝ) (a : D) :
    openingDual loc t z W i₀ tau a = ∑ j, max (dualTerm loc t z W i₀ tau a j) 0 := by
  classical
  unfold openingDual dualTerm
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

theorem openable_iff_linear_feasible (loc : D → X) (F W : Finset X) (v z lam eta : ℝ) (i : X)
    (hv : 0 < v) (hv1 : v < 1/6) (hz : 0 ≤ z) :
    etaOpenable loc F W (1-3*v) (1+v^2) v z lam eta i ↔
      ∃ tau : D → ℝ, ∃ y : F → D → D → ℝ, Feasible loc F W v z lam eta i tau y := by
  classical
  constructor
  · rintro ⟨tau,hb,hp,hd⟩
    refine ⟨tau,(fun f a j => max (dualTerm loc (1-3*v) z W f tau a j) 0),hb,?_,?_⟩
    · rwa [←payment_eq_linear loc W v z i tau hv hv1 hz hb]
    · intro f a ha
      refine ⟨fun j => ⟨le_max_right _ _,le_max_left _ _⟩,?_⟩
      rw [←dual_eq]
      exact hd f f.property a ha
  · rintro ⟨tau,y,hb,hp,hd⟩
    refine ⟨tau,hb,?_,?_⟩
    · rwa [payment_eq_linear loc W v z i tau hv hv1 hz hb]
    · intro f hf a ha
      rw [dual_eq]
      have hy := hd ⟨f,hf⟩ a ha
      exact (Finset.sum_le_sum (fun j _ => max_le (hy.1 j).2 (hy.1 j).1)).trans hy.2

end MetricKMedianRecovery.OpenabilityLinearization

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Geometry_Nearest
attribute [-instance] _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.RationalOpenability
open RationalLinearFeasibility OpenabilityLinearization
variable {D X : Type*} [Fintype D] [PseudoMetricSpace X] [DecidableEq X]

omit [Fintype D] [DecidableEq X] in
lemma nearest_cast (loc : D → X) (d : X → D → ℚ) (hd : ∀ f j, (d f j:ℝ)=dist f (loc j))
    (W : Finset X) (j : D) : (nearest d W j:ℝ)=nearestDistance (loc j) W := by
  classical
  unfold nearest nearestDistance
  split_ifs with h
  · obtain ⟨f,hf,he⟩ := Finset.exists_mem_eq_inf' h (fun f => d f j)
    have hmin : ∀ g ∈ W, d f j ≤ d g j := by
      intro g hg
      rw [←he]
      exact Finset.inf'_le _ hg
    apply le_antisymm
    · apply Finset.le_inf' h
      intro g hg
      rw [he,hd,dist_comm]
      have hh : (d f j:ℝ) ≤ (d g j:ℝ) := Rat.cast_le.mpr (hmin g hg)
      simpa only [hd,dist_comm] using hh
    · rw [he,hd,dist_comm]
      exact Finset.inf'_le _ hf
  · simp

omit [DecidableEq X] in
lemma payment_eval (loc : D → X) (d : X → D → ℚ) (hd : ∀ f j, (d f j:ℝ)=dist f (loc j))
    (F W : Finset X) (v z : ℚ) (i : X) (x : Variables D F → ℝ) :
    (paymentForm loc d F W v z i).realEval x =
      linearPayment loc (1-3*(v:ℝ)) (v:ℝ) (z:ℝ) W i (fun j => x (.inl j)) := by
  classical
  unfold paymentForm linearPayment
  rw [Form.realEval_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [Form.realEval_sub,Form.realEval_const,bid_eval]
  · push_cast
    rw [hd]
  · push_cast
    rw [hd]
  · push_cast
    rw [nearest_cast loc d hd,hd]

omit [DecidableEq X] in
lemma dual_eval (loc : D → X) (d : X → D → ℚ) (hd : ∀ f j, (d f j:ℝ)=dist f (loc j))
    (F W : Finset X) (v z : ℚ) (f : F) (a j : D) (x : Variables D F → ℝ) :
    (dualForm loc d F W v z f a j).realEval x =
      dualTerm loc (1-3*(v:ℝ)) (z:ℝ) W f (fun j => x (.inl j)) a j := by
  classical
  unfold dualForm dualTerm
  split_ifs <;> simp only [Form.realEval_sub,Form.realEval_const,bid_eval]
  · rw [hd]
  · push_cast
    rw [hd,hd]
    ring

omit [DecidableEq X] in
lemma system_iff (loc : D → X) (d : X → D → ℚ) (hd : ∀ f j, (d f j:ℝ)=dist f (loc j))
    (F W : Finset X) (v z lam eta : ℚ) (i : X) (x : Variables D F → ℝ) :
    (∀ k, (system loc d F W v z lam eta i k).realEval x ≤ 0) ↔
      Feasible loc F W (v:ℝ) (z:ℝ) (lam:ℝ) (eta:ℝ) i
        (fun j => x (.inl j)) (fun f a j => x (.inr (f,a,j))) := by
  classical
  have hcap (j : D) (f : X) : (((1-3*v)*d f j:ℚ):ℝ)=(1-3*(v:ℝ))*dist f (loc j) := by push_cast; rw [hd]
  have hphase : (((1+v^2)*z:ℚ):ℝ)=(1+(v:ℝ)^2)*(z:ℝ) := by push_cast; rfl
  have hpay : ((lam-(Fintype.card D:ℚ)*eta:ℚ):ℝ)=(lam:ℝ)-(Fintype.card D:ℝ)*(eta:ℝ) := by push_cast; rfl
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j hj
      have hl := h (.lower j)
      have hu := h (.upper j)
      simp only [system,ite_eq_left hj,Form.realEval_sub,Form.realEval_const,bid_eval,hphase] at hl hu
      refine ⟨by linarith,by linarith,?_,?_⟩
      · intro f hf
        have hh := h (.cap j ⟨f,hf⟩)
        simp only [system,ite_eq_left hj,Form.realEval_sub,Form.realEval_const,bid_eval,hcap] at hh
        rw [dist_comm] at hh
        linarith
      · intro hf
        have hh := h (.far j)
        have ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j ∧ (v:ℝ)*(z:ℝ)<dist i (loc j) := ⟨hj,hf⟩
        simp only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,bid_eval] at hh
        linarith
    · have hh := h .payment
      simp only [system,Form.realEval_sub,Form.realEval_const,payment_eval loc d hd,hpay] at hh
      linarith
    · intro f a ha
      refine ⟨?_,?_⟩
      · intro j
        have hl := h (.slackZero f a j)
        have ht := h (.slackTerm f a j)
        simp only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,slack_eval,Rat.cast_zero,zero_sub,
          dual_eval loc d hd] at hl ht
        constructor <;> linarith
      · have hh := h (.dual f a)
        simp only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,Form.realEval_sum,slack_eval] at hh
        linarith
  · rintro ⟨hb,hp,hdrow⟩ k
    cases k with
    | lower j =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,bid_eval,sub_nonpos] using (hb j ha).1
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | upper j =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,bid_eval,hphase,sub_nonpos] using (hb j ha).2.1
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | cap j f =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,bid_eval,hcap,sub_nonpos,dist_comm] using (hb j ha).2.2.1 f f.property
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | far j =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j ∧ (v:ℝ)*(z:ℝ)<dist i (loc j)
      · simp only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,bid_eval,(hb j ha.1).2.2.2 ha.2,sub_self,le_refl]
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | payment => simpa only [system,Form.realEval_sub,Form.realEval_const,payment_eval loc d hd,hpay,sub_nonpos] using hp
    | slackZero f a j =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W a
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,slack_eval,Rat.cast_zero,sub_nonpos] using (hdrow f a ha).1 j |>.1
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | slackTerm f a j =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W a
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,slack_eval,dual_eval loc d hd,sub_nonpos] using (hdrow f a ha).1 j |>.2
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]
    | dual f a =>
      by_cases ha : activeAt loc (1-3*(v:ℝ)) (z:ℝ) W a
      · simpa only [system,ite_eq_left ha,Form.realEval_sub,Form.realEval_const,Form.realEval_sum,slack_eval,sub_nonpos] using (hdrow f a ha).2
      · simp only [system,ite_eq_right ha,Form.realEval_const,Rat.cast_zero,le_refl]

end MetricKMedianRecovery.RationalOpenability

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_EnumeratedRow
attribute [-instance] _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.EffectiveOpenability
open RationalLinearFeasibility RationalOpenability OpenabilityLinearization
variable {D X : Type*} [Fintype D] [DecidableEq D] [DecidableEq X]

omit [Fintype D] [DecidableEq D] [DecidableEq X] in
lemma active_iff [PseudoMetricSpace X] (loc : D → X) (d : X → D → ℚ)
    (hd : ∀ f j, (d f j:ℝ)=dist f (loc j)) (v z : ℚ) (W : Finset X) (j : D) :
    active d v z W j ↔ activeAt loc (1-3*(v:ℝ)) (z:ℝ) W j := by
  have hh (f : X) : (((1-3*v)*d f j:ℚ):ℝ)=(1-3*(v:ℝ))*dist (loc j) f := by
    push_cast
    rw [hd,dist_comm]
  simp only [active,activeAt,←hh,Rat.cast_lt]

omit [Fintype D] in
lemma bid_eq (F : Type*) [DecidableEq F] (j : D) : bid F j=RationalOpenability.bid F j := by
  unfold bid RationalOpenability.bid
  exact congrArg (fun de : DecidableEq (Variables D F) => @Form.coord (Variables D F) de (.inl j))
    (Subsingleton.elim _ _)
omit [Fintype D] in
lemma slack_eq (F : Type*) [DecidableEq F] (f : F) (a j : D) : slack F f a j=RationalOpenability.slack f a j := by
  unfold slack RationalOpenability.slack
  exact congrArg (fun de : DecidableEq (Variables D F) => @Form.coord (Variables D F) de (.inr (f,a,j)))
    (Subsingleton.elim _ _)

lemma forms_eq [PseudoMetricSpace X] (loc : D → X) (d : X → D → ℚ)
    (hd : ∀ f j, (d f j:ℝ)=dist f (loc j)) (F W : Finset X) (v z lam eta : ℚ) (i : X) :
    forms d F W v z lam eta i=system loc d F W v z lam eta i := by
  classical
  have ha (j : D) := active_iff loc d hd v z W j
  have hn (j : D) : d i j ≤ v*z ↔ dist i (loc j) ≤ (v:ℝ)*(z:ℝ) := by
    rw [←hd,←Rat.cast_mul]
    exact Rat.cast_le.symm
  have hf (j : D) : v*z<d i j ↔ (v:ℝ)*(z:ℝ)<dist i (loc j) := by
    rw [←hd,←Rat.cast_mul]
    exact Rat.cast_lt.symm
  have hp : payment d F W v z i=paymentForm loc d F W v z i := by
    simp only [payment,paymentForm,ha,hn,bid_eq]
  have hdu (f : F) (a j : D) : dual d F W v z f a j=dualForm loc d F W v z f a j := by
    simp only [dual,dualForm,ha,bid_eq]
  funext k
  cases k <;> simp only [forms,system,ha,hf,hp,hdu,bid_eq,slack_eq]

end MetricKMedianRecovery.EffectiveOpenability

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_KindRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.EffectiveOpenability

section
open RationalOpenability
variable {D W F : Type*}

lemma mem_kindRows (ds : List D) (ws : List W) (fs : List F)
    (hd : ∀ j, j∈ds) (hw : ∀ f, f∈ws) (hf : ∀ f, f∈fs) (k : Kind D W F) :
    k ∈ kindRows ds ws fs := by
  cases k <;> simp [kindRows,List.mem_append,List.mem_map,List.mem_flatMap,hd,hw,hf]

lemma mem_subtypeList {m : ℕ} (F : Finset (Fin m)) (f : F) : f∈subtypeList F := by
  exact List.mem_ofFn.mpr ⟨(F.orderIsoOfFin rfl).symm f,by simp⟩

end

open RationalOpenability OpenabilityLinearization

end MetricKMedianRecovery.EffectiveOpenability

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_StoredForms
attribute [-instance] _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexDecidableEq _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.EffectiveOpenability
open RationalLinearFeasibility RationalOpenability OpenabilityLinearization

lemma storedOpening_witness {m d : ℕ} [PseudoMetricSpace (Fin m)]
    (loc : Fin d → Fin m) (distance : Fin m → Fin d → ℚ)
    (hd : ∀ f j,(distance f j:ℝ)=dist f (loc j))
    (F W : Finset (Fin m)) (v z lam eta : ℚ) (i : Fin m)
    (x : Variables (Fin d) F → ℚ) (hx : storedOpening distance F W v z lam eta i=some x) :
    Feasible loc F W (v:ℝ) (z:ℝ) (lam:ℝ) (eta:ℝ) i
      (fun j => (x (.inl j):ℝ)) (fun f a j => (x (.inr (f,a,j)):ℝ)) := by
  have hs := (storedForms_sound_s238r _ _ _ _ x hx).1
  apply (system_iff loc distance hd F W v z lam eta i (fun j => (x j:ℝ))).mp
  intro k
  rw [←forms_eq loc distance hd,Form.realEval_cast]
  exact_mod_cast hs k (mem_kindRows _ _ _ (by simp) (mem_subtypeList W) (mem_subtypeList F) k)

lemma storedOpening_sound {m d : ℕ} [PseudoMetricSpace (Fin m)]
    (loc : Fin d → Fin m) (distance : Fin m → Fin d → ℚ)
    (hd : ∀ f j,(distance f j:ℝ)=dist f (loc j))
    (F W : Finset (Fin m)) (v z lam eta : ℚ) (i : Fin m)
    (hv : (0:ℝ)<(v:ℝ)) (hv1 : (v:ℝ)<1/6) (hz : (0:ℝ)≤(z:ℝ))
    (x : Variables (Fin d) F → ℚ) (hx : storedOpening distance F W v z lam eta i=some x) :
    etaOpenable loc F W (1-3*(v:ℝ)) (1+(v:ℝ)^2) (v:ℝ) (z:ℝ) (lam:ℝ) (eta:ℝ) i := by
  apply (openable_iff_linear_feasible loc F W (v:ℝ) (z:ℝ) (lam:ℝ) (eta:ℝ) i hv hv1 hz).mpr
  exact ⟨_,_,storedOpening_witness loc distance hd F W v z lam eta i x hx⟩

end MetricKMedianRecovery.EffectiveOpenability

namespace MetricKMedianRecovery.RationalPhase
open EffectiveOpenability OrdinaryProducer OpenabilityLinearization

lemma first_some {m d : ℕ} (distance : Fin m → Fin d → ℚ) (F W : Finset (Fin m))
    (v z lam : ℚ) (todo : List (Fin m)) (e : Event m d)
    (he : first distance F W v z lam todo=some e) :
    e.facility∈F ∧ e.facility∉W ∧ ∃ x,
      storedOpening distance F W v z lam 0 e.facility=some x ∧
      ∀ j : Fin d,e.bid[j]=x (.inl j) := by
  induction todo with
  | nil => cases he
  | cons i todo ih =>
    simp only [first] at he
    split at he
    next hi =>
      cases hx : storedOpening distance F W v z lam 0 i with
      | none => rw [hx] at he; exact ih he
      | some x =>
        rw [hx] at he
        have he' : (⟨i,Vector.ofFn (fun j => x (.inl j))⟩ : Event m d)=e := Option.some.inj he
        subst e
        exact ⟨hi.1,hi.2,x,hx,by intro j; simp⟩
    next hi => exact ih he

end MetricKMedianRecovery.RationalPhase

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_Entry
attribute [-instance] _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexDecidableEq _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.RationalPhase
open EffectiveOpenability PhaseSequence PhaseHistoryTransfer PhaseMergeCompletion OrdinaryProducer

lemma finish_prefix {m d : ℕ} [PseudoMetricSpace (Fin m)]
    (loc : Fin d → Fin m) (distance : Fin m → Fin d → ℚ)
    (hd : ∀ f j,(distance f j:ℝ)=dist f (loc j))
    (F B : Finset (Fin m)) (v lam : ℚ)
    (hv : (0:ℝ)<(v:ℝ)) (hv1 : (v:ℝ)<1/6)
    (fuel : ℕ) (s : State m d) (hz : (0:ℝ)≤(s.phase:ℝ)) (hQ : s.opened⊆F∪B) :
    let r := finish distance F v lam fuel s
    Prefix loc F B (v:ℝ) (s.phase:ℝ) (lam:ℝ) 0 s.opened (r.2.map Event.facility) ∧
    (∀ i∈r.2.map Event.facility,i∈F) ∧
    r.1.opened=s.opened∪(r.2.map Event.facility).toFinset := by
  induction fuel generalizing s with
  | zero =>
    simp only [finish,List.map_nil,List.toFinset_nil,Finset.union_empty,List.not_mem_nil,
      false_implies,implies_true,and_true]
    exact .nil _
  | succ fuel ih =>
    cases he : first distance F s.opened v s.phase lam (List.ofFn (fun i : Fin m => i)) with
    | none =>
      simp only [finish,he,List.map_nil,List.toFinset_nil,Finset.union_empty,List.not_mem_nil,
        false_implies,implies_true,and_true]
      exact .nil _
    | some e =>
      obtain ⟨hi,hin,x,hx,_⟩ := first_some distance F s.opened v s.phase lam _ e he
      have hu : (update distance v s e).opened⊆F∪B := Finset.insert_subset (Finset.mem_union_left B hi) hQ
      obtain ⟨hp,hr,hs⟩ := ih (update distance v s e) hz hu
      have hop := storedOpening_sound loc distance hd F s.opened v s.phase lam 0 e.facility hv hv1 hz x hx
      have hentry : Entry loc F B s.opened (v:ℝ) (s.phase:ℝ) (lam:ℝ) 0 e.facility :=
        ⟨hin,Or.inr ⟨hi,s.opened,Finset.Subset.refl _,hQ,by simpa only [Rat.cast_zero] using hop⟩⟩
      simp only [finish,he,List.map_cons]
      refine ⟨.cons hentry hp,?_,?_⟩
      · intro i hi'
        rcases List.mem_cons.mp hi' with rfl|hi'
        · exact hi
        · exact hr i hi'
      · rw [hs,List.toFinset_cons]
        change insert e.facility s.opened ∪ _=s.opened∪insert e.facility _
        simp only [Finset.insert_union,Finset.union_insert]

theorem historyRun_spec {m d : ℕ} [PseudoMetricSpace (Fin m)]
    (loc : Fin d → Fin m) (distance : Fin m → Fin d → ℚ)
    (hd : ∀ f j,(distance f j:ℝ)=dist f (loc j))
    (F B : Finset (Fin m)) (v lam : ℚ)
    (hv : (0:ℝ)<(v:ℝ)) (hv1 : (v:ℝ)<1/6)
    (n q : ℕ) (s : State m d) (hz : s.phase=(1+v^2)^q) (hQ : s.opened⊆F∪B) :
    let r := historyRun distance F v lam n s
    r.2.length=n ∧ History loc F B (v:ℝ) (lam:ℝ) 0 q s.opened r.2 ∧
    Regular F r.2 ∧ after s.opened r.2=r.1.opened := by
  induction n generalizing q s with
  | zero =>
    dsimp only [historyRun,after]
    exact ⟨rfl,.nil _ _,by simp only [Regular,List.not_mem_nil,false_implies,implies_true],rfl⟩
  | succ n ih =>
    let r := finish distance F v lam F.card s
    have hphase : (s.phase:ℝ)=(1+(v:ℝ)^2)^q := by rw [hz]; push_cast; rfl
    have hnonneg : (0:ℝ)≤(s.phase:ℝ) := by rw [hphase]; positivity
    obtain ⟨_,_,_,_,hhi,hp,hm⟩ := complete_spec_s238r loc distance hd F v lam hv hv1 s hnonneg
    change r.1.opened⊆s.opened∪F at hhi
    change r.1.phase=s.phase at hp
    obtain ⟨hprefix,hregular,hopened⟩ := finish_prefix loc distance hd F B v lam hv hv1 F.card s hnonneg hQ
    change Prefix loc F B (v:ℝ) (s.phase:ℝ) (lam:ℝ) 0 s.opened (r.2.map Event.facility) at hprefix
    change (∀ i∈r.2.map Event.facility,i∈F) at hregular
    change r.1.opened=s.opened∪(r.2.map Event.facility).toFinset at hopened
    have hvalid : Valid loc F B s.opened (v:ℝ) ((1+(v:ℝ)^2)^q) (lam:ℝ) 0 (r.2.map Event.facility) := by
      refine ⟨by simpa only [hphase] using hprefix,?_⟩
      rw [←hopened]
      change PhaseMaximal loc F (v:ℝ) (lam:ℝ) r.1.real at hm
      simpa only [PhaseMaximal,PhaseSequence.Maximal,State.real,hp,hphase] using hm
    have hnextphase : (advance distance v r.1).phase=(1+v^2)^(q+1) := by
      change (1+v^2)*r.1.phase=_
      rw [hp,hz,pow_succ]
      ring
    have hnextQ : (advance distance v r.1).opened⊆F∪B :=
      hhi.trans (Finset.union_subset hQ Finset.subset_union_left)
    obtain ⟨htlen,hthist,htreg,htafter⟩ := ih (q+1) (advance distance v r.1) hnextphase hnextQ
    dsimp only [historyRun]
    refine ⟨by simpa only [List.length_cons] using congrArg (·+1) htlen,?_,?_,?_⟩
    · apply History.cons hvalid
      rw [←hopened]
      exact hthist
    · intro H hH
      rcases List.mem_cons.mp hH with rfl|hH
      · exact hregular
      · exact htreg H hH
    · change after (s.opened∪(r.2.map Event.facility).toFinset) _=_
      rw [←hopened]
      exact htafter

end MetricKMedianRecovery.RationalPhase

end OAI
end

section
-- module Solutions.Q238_KM.KMedianRecovery_Recovery_MergeCross
attribute [-instance] _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexDecidableEq _root_.OAI.MetricKMedianRecovery.Categorical.binaryOracleIndexFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.CanonicalMergeCrossing
open PhaseSequence PhaseHistoryTransfer PhaseMergeCompletion PhaseMergeRefinement PhaseCountCrossing
variable {D X : Type*} [Fintype D] [PseudoMetricSpace X] [DecidableEq X]

lemma continuation_spec_s238r_oai {m d : ℕ} [PseudoMetricSpace (Fin m)]
    (loc : Fin d → Fin m) (distance : Fin m → Fin d → ℚ)
    (hd : ∀ f j,(distance f j:ℝ)=dist f (loc j))
    (F B Q : Finset (Fin m)) (v lam : ℚ)
    (hv : (0:ℝ)<(v:ℝ)) (hv1 : (v:ℝ)<1/6) (q n : ℕ) (hQ : Q⊆F∪B) :
    Runs loc F B Q v lam q n (continuation distance F v lam q n Q) := by
  obtain ⟨hn,hh,hr,_⟩ := RationalPhase.historyRun_spec loc distance hd F B v lam hv hv1 n q
    ⟨Q,(1+v^2)^q,Vector.replicate d 0⟩ rfl hQ
  exact ⟨hn,hh,hr⟩

end MetricKMedianRecovery.CanonicalMergeCrossing

end OAI
end

theorem solution : type_of% @OAI.MetricKMedianRecovery.CanonicalMergeCrossing.continuation_spec_s238r_oai := @OAI.MetricKMedianRecovery.CanonicalMergeCrossing.continuation_spec_s238r_oai
