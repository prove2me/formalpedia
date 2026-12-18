-- Prove2me | solution 1 for LaborFisherCE.algorithm_progress
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:25:34.575277+00:00
-- url     : https://prove2.me/submissions/4bb2c46a-ce65-4b57-8bea-93afa8bf6248

import Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset Classical Set

private def best {k} (v : Fin k → ℝ) (l : Fin k) := ∀ t, v t ≤ v l
private def boost {k} (T : Finset (Fin k)) (a : ℝ) (v : Fin k → ℝ) (l : Fin k) :=
  if l ∈ T then a * v l else v l

private lemma boost_cont {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    Continuous (fun a => boost T a v l) := by
  by_cases h : l ∈ T <;> simp [boost,h] <;> fun_prop

private lemma closed_wins {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    IsClosed {a | best (boost T a v) l} := by
  unfold best
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_le (boost_cont T v r) (boost_cont T v l)

private lemma user_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) i l :
    IsMBB M.v (scaleOn S a p) i l ↔ best (boost Sᶜ a (fun r => M.v i r / p r)) l := by
  have H r : M.v i r / scaleOn S a p r * a = boost Sᶜ a (fun r => M.v i r / p r) r := by
    by_cases hr : r ∈ S
    · simp [scaleOn,hr,boost]; field_simp
    · simp [scaleOn,hr,boost,mul_comm]
  simp only [IsMBB,best,← H,mul_le_mul_iff_left₀ ha]

private lemma worker_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (hc : ∀ j l, 0 < M.c j l) (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) j l :
    IsMPB M.c (scaleOn S a p) l j ↔ best (boost S a (fun r => p r / M.c j r)) l := by
  have H r : 0 < scaleOn S a p r := by unfold scaleOn; split <;> first | exact mul_pos ha (hp r) | exact hp r
  have W r : scaleOn S a p r / M.c j r = boost S a (fun r => p r / M.c j r) r := by
    by_cases h : r ∈ S <;> simp [scaleOn,boost,h,mul_div_assoc]
  unfold IsMPB best
  simp only [← W,div_le_div_iff₀ (H _) (H _),div_le_div_iff₀ (hc _ _) (hc _ _)]
  simp [mul_comm]

private lemma scale_one {k} (S : Finset (Fin k)) (p : Fin k → ℝ) : scaleOn S 1 p = p := by
  ext l; simp [scaleOn]

private lemma boost_one {k} (T : Finset (Fin k)) (v : Fin k → ℝ) : boost T 1 v = v := by
  ext l; simp [boost]

private lemma chooseLarge {k} (d : Fin k → ℝ) : ∃ S, IsLargeSurplusSet k d S := by
  classical
  let S₀ := univ.filter fun l => ∀ t, d t ≤ d l
  let A := univ.filter (Relation.ReflTransGen (GrowStep k d) S₀)
  have head : S₀ ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image A Finset.card ⟨S₀,head⟩
  refine ⟨S,S₀,fun l => by simp [S₀],(mem_filter.mp hs).2,?_⟩
  rintro ⟨T,hT⟩
  have hmem : T ∈ A := mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hs).2).tail hT⟩
  obtain ⟨l,hl,_,_,rfl⟩ := hT
  simpa [card_insert_of_notMem hl] using hmax _ hmem

private lemma price_event {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {lam : ℝ} (hlam : 0 < lam) (s : AlgState n m k) (h : AlgorithmInvariant M lam s)
    (ph : s.phase = Phase.price) :
    ∃ a, 1<a ∧ NewEdge M s.p (scaleOn s.S a s.p) ∧
    ∀ t, 1<t → t<a → ¬ NewEdge M s.p (scaleOn s.S t s.p) := by
  classical
  have hc := h.corr (by simp [ph]) (by simp [ph])
  have outside : ∃ j r, r ∉ s.S ∧ 0 < s.e j r := by
    by_contra! hn
    have hw (j) : ∑ l ∈ s.S, s.e j l = M.E j := by
      rw [← h.er j]
      exact sum_subset (subset_univ _) fun l _ hl => le_antisymm (hn j l hl) (h.en j l)
    have H := sum_pos (fun l (hl : l ∈ s.S) => (mul_pos hlam (hc.pos l hl)).trans (hc.lower l hl)) hc.nonempty
    simp only [surplus,sum_sub_distrib,sub_pos] at H
    rw [sum_comm,sum_comm (s := s.S)] at H
    simp_rw [hw] at H
    have B := sum_le_sum (s := univ) fun i _ =>
      (sum_le_univ_sum_of_nonneg (s := s.S) (fun t => h.bn i t)).trans (h.br i).le
    have bal : ∑ i, M.B i = ∑ j, M.E j := hm.1.2.2.2.2.2
    linarith
  obtain ⟨j,r,hr,her⟩ := outside
  let v l := s.p l / M.c j l
  have hpos l : 0 < v l := div_pos (h.pp _) (ha.2.1 _ _)
  have H (l) : IsMPB M.c s.p l j ↔ best v l := by
    simpa [v,scale_one,boost_one] using worker_wins M s.p h.pp ha.2.1 s.S 1 one_pos j l
  have hmax := (H r).1 (h.es j r her)
  obtain ⟨q,hq,hbest⟩ := exists_max_image s.S v hc.nonempty
  have hnot : ¬ IsMPB M.c s.p q j := fun h' => h.noEarn ph ⟨j,q,r,hq,hr,her,h'⟩
  have hlt : v q < v r := lt_of_le_of_ne (hmax q) (fun he => hnot ((H q).2 (fun t => he ▸ hmax t)))
  let b := v r/v q
  have hb : 1<b := (one_lt_div (hpos q)).mpr hlt
  have heq : b*v q=v r := div_mul_cancel₀ _ (hpos _).ne'
  have hit : NewEdge M s.p (scaleOn s.S b s.p) := by
    refine Or.inr ⟨q,j,(worker_wins M s.p h.pp ha.2.1 s.S b (zero_lt_one.trans hb) j q).2 ?_,hnot⟩
    change best (boost s.S b v) q
    intro t
    by_cases ht : t ∈ s.S
    · simpa [boost,ht,hq] using mul_le_mul_of_nonneg_left (hbest t ht) (zero_lt_one.trans hb).le
    · simpa [boost,ht,hq,heq] using hmax t
  let event (t : ℝ) := (∃ i l, best (boost s.Sᶜ t (fun r => M.v i r/s.p r)) l ∧ ¬IsMBB M.v s.p i l) ∨
      ∃ j l, best (boost s.S t (fun r => s.p r/M.c j r)) l ∧ ¬IsMPB M.c s.p l j
  have closed' : IsClosed {t | event t} := by
    have closed_some {I J : Type} [Finite I] [Finite J] (P : I → J → ℝ → Prop)
        (c : ∀ i l, IsClosed {t | P i l t}) : IsClosed {t | ∃ i l, P i l t} := by
      simp_rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun l => c i l
    exact (closed_some _ (fun i l => (closed_wins _ _ _).inter isClosed_const)).union
      (closed_some _ (fun j l => (closed_wins _ _ _).inter isClosed_const))
  have equiv (a : ℝ) (ha' : 0<a) : event a ↔ NewEdge M s.p (scaleOn s.S a s.p) := by
    simp only [event,NewEdge,user_wins M _ h.pp _ _ ha',worker_wins M _ h.pp ha.2.1 _ _ ha']
    grind
  let A := Set.Icc 1 b ∩ {t | event t}
  have hA : IsCompact A := isCompact_Icc.inter_right closed'
  obtain ⟨a,ha',hmin⟩ := hA.exists_isMinOn ⟨b,⟨hb.le,le_rfl⟩,(equiv b (zero_lt_one.trans hb)).2 hit⟩ continuous_id.continuousOn
  have h1 : 1 < a := lt_of_le_of_ne ha'.1.1 (by
    rintro rfl
    have := (equiv _ one_pos).1 ha'.2
    simpa [scale_one,NewEdge] using this)
  refine ⟨a,h1,(equiv a (zero_lt_one.trans h1)).1 ha'.2,?_⟩
  intro t ht ht' H
  exact ht'.not_ge (hmin ⟨⟨ht.le,ht'.le.trans ha'.1.2⟩,(equiv _ (zero_lt_one.trans ht)).2 H⟩)

theorem solution {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (eps lam : ℝ) (heps : 0<eps) (hlam : 0<lam) (hlam' : lam<1) (s : AlgState n m k)
    (hs : Reachable M eps lam s) (hd : s.phase ≠ Phase.done) : ∃ s', Step M eps lam s s' := by
  classical
  have h := reachable_invariant M hm ha heps hlam' s hs
  cases ph : s.phase with
  | check =>
    by_cases H : ∃ l, eps < |surplus s.b s.e l|
    · obtain ⟨S,hS⟩ := chooseLarge (surplus s.b s.e)
      exact ⟨_,Step.start s S ph H hS⟩
    · push Not at H; exact ⟨_,Step.stop s ph H⟩
  | spend =>
    by_cases H : ∃ i l r, SpendMoveAvail M s i l r
    · obtain ⟨i,l,r,hr⟩ := H; exact ⟨_,Step.spend s i l r ph hr⟩
    · exact ⟨_,Step.spendEnd s ph H⟩
  | earn =>
    by_cases H : ∃ j l r, EarnMoveAvail M s j l r
    · obtain ⟨j,l,r,hr⟩ := H; exact ⟨_,Step.earn s j l r ph hr⟩
    · exact ⟨_,Step.earnEnd s ph H⟩
  | price =>
    obtain ⟨a,h1,hh,hmin⟩ := price_event M hm ha hlam s h ph
    exact ⟨_,Step.price s a ph h1 hh hmin⟩
  | done => contradiction
