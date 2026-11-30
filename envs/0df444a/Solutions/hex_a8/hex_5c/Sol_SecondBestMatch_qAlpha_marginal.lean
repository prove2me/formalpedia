-- Prove2me | solution 1 for SecondBestMatch.qAlpha_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:28.602858+00:00
-- url     : https://prove2.me/submissions/6cd3b7ed-8648-4275-ab84-e1bd48bddd0b

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_47.hex_bc.Def_SecondBestMatch_qAlpha
import Definitions.hex_5f.hex_fc.Def_SecondBestMatch_edgeProb


open MeasureTheory Set MatchingGFT.TightE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SecondBestMatch.INFRANF

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)

namespace AuxC

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem add_ne_top' {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all
  all_goals (rw [← EReal.coe_add]; exact EReal.coe_ne_top _)

theorem sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal) (h : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_ne_top' (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_shift {ι α : Type*} [AddCommMonoid α] [DecidableEq ι] (M : Finset ι) (p : ι → Prop)
    (huniq : ∀ e ∈ M, ∀ e' ∈ M, p e → p e' → e = e') (w w' : ι → α) (d : α)
    (hw : ∀ e ∈ M, ¬ p e → w' e = w e) (hw' : ∀ e ∈ M, p e → w' e = w e + d) :
    ((∃ e ∈ M, p e) → ∑ e ∈ M, w' e = (∑ e ∈ M, w e) + d) ∧
    ((¬ ∃ e ∈ M, p e) → ∑ e ∈ M, w' e = ∑ e ∈ M, w e) := by
  constructor
  · rintro ⟨e0, he0, hp0⟩
    have hM : M = insert e0 (M.erase e0) := (Finset.insert_erase he0).symm
    have hrest : ∀ e ∈ M.erase e0, ¬ p e := by
      intro e he hpe
      exact (Finset.ne_of_mem_erase he) (huniq e (Finset.mem_of_mem_erase he) e0 he0 hpe hp0)
    have h1 : ∑ e ∈ M.erase e0, w' e = ∑ e ∈ M.erase e0, w e :=
      Finset.sum_congr rfl fun e he => hw e (Finset.mem_of_mem_erase he) (hrest e he)
    rw [hM, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _),
      h1, hw' e0 he0 hp0]
    abel
  · intro hex
    exact Finset.sum_congr rfl fun e he => hw e he fun hp => hex ⟨e, he, hp⟩

theorem shift_id1 (a b c : ℝ) :
    ((b : EReal) - (c : EReal)) = ((a : EReal) - (c : EReal)) + ((b - a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring

theorem shift_id2 (φ : EReal) (c x : ℝ) :
    φ - (x : EReal) = (φ - (c : EReal)) + ((c - x : ℝ) : EReal) := by
  induction φ using EReal.rec
  · simp
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp [-EReal.coe_sub]

theorem shift_id3 (ψ : EReal) (v x : ℝ) :
    (x : EReal) - ψ = ((v : EReal) - ψ) + ((x - v : ℝ) : EReal) := by
  induction ψ using EReal.rec
  · simp [-EReal.coe_sub]
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp

end AuxC

theorem tbm_spec (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal) :
    tieBrokenMax m rank score ∈ m.family ∧
    (∀ M' ∈ m.family, score M' ≤ score (tieBrokenMax m rank score)) ∧
    ∀ M' ∈ m.family, score M' = score (tieBrokenMax m rank score) →
      rank (tieBrokenMax m rank score) ≤ rank M' := by
  classical
  have hex : ∃ M, M ∈ m.family ∧ (∀ M' ∈ m.family, score M' ≤ score M) ∧
      ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M' := by
    obtain ⟨M1, hM1, hmax⟩ := m.family.exists_max_image score hm.family_nonempty
    have hT : (m.family.filter (fun M => score M = score M1)).Nonempty :=
      ⟨M1, Finset.mem_filter.2 ⟨hM1, rfl⟩⟩
    obtain ⟨M2, hM2, hmin⟩ := (m.family.filter (fun M => score M = score M1)).exists_min_image rank hT
    rw [Finset.mem_filter] at hM2
    refine ⟨M2, hM2.1, fun M' hM' => hM2.2 ▸ hmax M' hM', fun M' hM' heq => ?_⟩
    exact hmin M' (Finset.mem_filter.2 ⟨hM', heq.trans hM2.2⟩)
  exact Classical.epsilon_spec hex

theorem tbm_eq_of (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal)
    (M : Finset (B × S)) (hM : M ∈ m.family) (hmax : ∀ M' ∈ m.family, score M' ≤ score M)
    (hrk : ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M') :
    tieBrokenMax m rank score = M := by
  obtain ⟨h1, h2, h3⟩ := tbm_spec m rank hm hrank score
  have he : score M = score (tieBrokenMax m rank score) := le_antisymm (h2 M hM) (hmax _ h1)
  exact hrank (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hM)
    (le_antisymm (h3 M hM he) (hrk _ h1 he.symm))

/-- Stability: if the old maximizer is still a maximizer of the new score and every new tie with
it was an old tie, the tie-broken maximizer is unchanged. -/
theorem tbm_stable (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (h1 : ∀ M ∈ m.family, s' M ≤ s' (tieBrokenMax m rank s))
    (h2 : ∀ M ∈ m.family, s' M = s' (tieBrokenMax m rank s) → s M = s (tieBrokenMax m rank s)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, -, h3⟩ := tbm_spec m rank hm hrank s
  refine tbm_eq_of m rank hm hrank s' _ h0 h1 ?_
  intro M' hM' heq
  exact h3 M' hM' (h2 M' hM' heq)

theorem family_subset_edges (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    M ⊆ m.edges := by
  exact (hm.family_matching M hM).1

/-- In a feasible allocation every buyer is on at most one edge, and every seller too. -/
theorem family_unique (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') := by
  have h := (hm.family_matching M hM).2
  exact ⟨fun e he e' he' h1 => h e he e' he' (Or.inl h1), fun e he e' he' h2 => h e he e' he' (Or.inr h2)⟩

namespace AuxC

theorem empty_mem (hm : m.IsValid) : (∅ : Finset (B × S)) ∈ m.family := by
  obtain ⟨M, hM⟩ := hm.family_nonempty
  exact hm.family_downward M hM ∅ (Finset.empty_subset _)

theorem tbm_shift (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (P : Finset (B × S) → Prop) (d : ℝ) (hd : 0 ≤ d) (hP0 : P (tieBrokenMax m rank s))
    (hshift : ∀ M ∈ m.family, (P M → s' M = s M + (d : EReal)) ∧ (¬ P M → s' M = s M)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank s
  have hs0 : s' (tieBrokenMax m rank s) = s (tieBrokenMax m rank s) + d := (hshift _ h0).1 hP0
  have hd' : (0 : EReal) ≤ (d : EReal) := by exact_mod_cast hd
  apply tbm_stable m rank hm hrank s s'
  · intro M hM
    rw [hs0]
    by_cases hP : P M
    · rw [(hshift M hM).1 hP]
      have := hmax M hM
      gcongr
    · rw [(hshift M hM).2 hP]
      exact (hmax M hM).trans (le_add_of_nonneg_right hd')
  · intro M hM heq
    rw [hs0] at heq
    by_cases hP : P M
    · rw [(hshift M hM).1 hP] at heq
      have := congrArg (fun x => x - (d : EReal)) heq
      simpa [EReal.add_sub_cancel_right] using this
    · rw [(hshift M hM).2 hP] at heq
      exact le_antisymm (hmax M hM) (heq ▸ le_add_of_nonneg_right hd')

theorem edge_core (hm : m.IsValid) (w : B × S → EReal) (hw : ∀ e, w e ≠ ⊤) (M0 : Finset (B × S))
    (h0 : M0 ∈ m.family) (hmax : ∀ M' ∈ m.family, ∑ e ∈ M', w e ≤ ∑ e ∈ M0, w e)
    (e : B × S) (he : e ∈ M0) : w e ≠ ⊥ ∧ 0 ≤ w e := by
  classical
  have hnn : (0 : EReal) ≤ ∑ e ∈ M0, w e := by simpa using hmax ∅ (empty_mem m hm)
  have hle := hmax _ (hm.family_downward _ h0 _ (Finset.erase_subset e M0))
  rw [← Finset.add_sum_erase _ _ he] at hnn hle
  have hr : ∑ x ∈ M0.erase e, w x ≠ ⊤ := sum_ne_top _ _ (fun i _ => hw i)
  have hwb : w e ≠ ⊥ := by
    intro hb; rw [hb, EReal.bot_add] at hnn; simp at hnn
  have hrb : ∑ x ∈ M0.erase e, w x ≠ ⊥ := by
    intro hb; rw [hb, EReal.add_bot] at hnn; simp at hnn
  refine ⟨hwb, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, w e = a := ⟨(w e).toReal, (EReal.coe_toReal (hw e) hwb).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∑ x ∈ M0.erase e, w x = b :=
    ⟨_, (EReal.coe_toReal hr hrb).symm⟩
  rw [ha, hb] at hle
  rw [ha]
  rw [← EReal.coe_add] at hle
  norm_cast at hle ⊢
  linarith

end AuxC

theorem firstBest_edge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {e : B × S} (he : e ∈ firstBest m rank t) : t.2 e.2 ≤ t.1 e.1 := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  have := AuxC.edge_core m hm (fun e => ((t.1 e.1 - t.2 e.2 : ℝ) : EReal)) (fun _ => EReal.coe_ne_top _)
    (firstBest m rank t) h0 (fun M' hM' => by
      have key : ∀ M : Finset (B × S), ((gft M t : ℝ) : EReal) =
          ∑ e ∈ M, ((t.1 e.1 - t.2 e.2 : ℝ) : EReal) := fun M => AuxC.coe_sum _ _
      rw [← key, ← key]; exact hmax M' hM') e he
  have h2 := this.2
  norm_cast at h2
  linarith

theorem firstBest_buyer_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B)
    (x : ℝ) (hi : buyerMatched (firstBest m rank t) i) (hx : t.1 i ≤ x) :
    firstBest m rank (updateBuyer t i x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => buyerMatched M i) (x - t.1 i) (by linarith) hi ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.1 = i)
    (fun e he e' he' h1 h2 => hu.1 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateBuyer t i x).1 e.1 - (updateBuyer t i x).2 e.2) (x - t.1 i)
    (fun e _ hne => by simp [updateBuyer, Function.update_apply, hne])
    (fun e _ heq => by simp [updateBuyer, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP

theorem firstBest_seller_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S)
    (x : ℝ) (hj : sellerMatched (firstBest m rank t) j) (hx : x ≤ t.2 j) :
    firstBest m rank (updateSeller t j x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => sellerMatched M j) (t.2 j - x) (by linarith) hj ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.2 = j)
    (fun e he e' he' h1 h2 => hu.2 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateSeller t j x).1 e.1 - (updateSeller t j x).2 e.2) (t.2 j - x)
    (fun e _ hne => by simp [updateSeller, Function.update_apply, hne])
    (fun e _ heq => by simp [updateSeller, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP

/-- First best dominates every feasible allocation. -/
theorem gft_le_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {M : Finset (B × S)} (hM : M ∈ m.family) : gft M t ≤ gft (firstBest m rank t) t := by
  obtain ⟨-, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  exact_mod_cast hmax M hM


/-- The fibres of a tie-broken maximizer with measurable (extended-real) scores are measurable. -/
theorem measurableSet_tbm (hm : m.IsValid) (hrank : IsTieOrder m rank)
    (score : Profile B S → Finset (B × S) → EReal) (hs : ∀ M, Measurable fun t => score t M)
    (M : Finset (B × S)) : MeasurableSet {t | tieBrokenMax m rank (score t) = M} := by
  have key : {t | tieBrokenMax m rank (score t) = M} = {t | M ∈ m.family ∧ ∀ M' ∈ m.family,
      score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')} := by
    ext t; simp only [mem_ofPred_eq]; constructor
    · rintro rfl
      obtain ⟨h1, h2, h3⟩ := tbm_spec m rank hm hrank (score t)
      exact ⟨h1, fun M' hM' => ⟨h2 M' hM', h3 M' hM'⟩⟩
    · rintro ⟨h1, h2⟩
      exact tbm_eq_of m rank hm hrank (score t) M h1 (fun M' hM' => (h2 M' hM').1)
        (fun M' hM' => (h2 M' hM').2)
  rw [key]
  by_cases hM : M ∈ m.family
  · simp only [hM, true_and]
    have : {t | ∀ M' ∈ m.family, score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')}
        = ⋂ M' ∈ m.family, ({t | score t M' ≤ score t M} ∩
          ({t | score t M' ≤ score t M ∧ score t M ≤ score t M'}ᶜ ∪ {_t | rank M ≤ rank M'})) := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
      constructor
      · intro h M' hM'
        refine ⟨(h M' hM').1, ?_⟩
        by_cases hr : rank M ≤ rank M'
        · exact Or.inr hr
        · left; rintro ⟨a, b⟩; exact hr ((h M' hM').2 (le_antisymm a b))
      · intro h M' hM'
        refine ⟨(h M' hM').1, fun heq => ?_⟩
        rcases (h M' hM').2 with h' | h'
        · exact absurd ⟨heq.le, heq.ge⟩ h'
        · exact h'
    rw [this]
    refine Finset.measurableSet_biInter _ fun M' _ => ?_
    exact (measurableSet_le (hs M') (hs M)).inter
      (((measurableSet_le (hs M') (hs M)).inter (measurableSet_le (hs M) (hs M'))).compl.union
        (MeasurableSet.const _))
  · simp [hM]

theorem AuxM.measurable_gft (M : Finset (B × S)) : Measurable fun t : Profile B S => gft M t := by
  unfold gft
  exact Finset.measurable_sum M fun e _ =>
    ((measurable_pi_apply e.1).comp measurable_fst).sub ((measurable_pi_apply e.2).comp measurable_snd)

theorem AuxM.measurable_ereal_sub {α : Type*} [MeasurableSpace α] {f g : α → EReal}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x - g x := by
  simp_rw [sub_eq_add_neg]; exact hf.add (continuous_neg.measurable.comp hg)

theorem measurableSet_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (M : Finset (B × S)) :
    MeasurableSet {t | firstBest m rank t = M} :=
  measurableSet_tbm m rank hm hrank (fun t M => ((gft M t : ℝ) : EReal))
    (fun M => (AuxM.measurable_gft M).coe_real_ereal) M


theorem measurableSet_mem_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (e : B × S) :
    MeasurableSet {t : Profile B S | e ∈ firstBest m rank t} := by
  have : {t : Profile B S | e ∈ firstBest m rank t} =
      ⋃ M ∈ m.family.filter (fun M => e ∈ M), {t | firstBest m rank t = M} := by
    ext t; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro h; exact ⟨_, ⟨(tbm_spec m rank hm hrank _).1, h⟩, rfl⟩
    · rintro ⟨M, ⟨-, hM⟩, rfl⟩; exact hM
  rw [this]
  exact Finset.measurableSet_biUnion _ fun M _ => measurableSet_firstBest m rank hm hrank M

end SecondBestMatch.INFRANF



open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch.INFRAQ

theorem sum_powerset_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) (e : ι)
    (he : e ∈ s) :
    ∑ t ∈ s.powerset.filter (fun t => e ∈ t), (∏ i ∈ t, f i) * ∏ i ∈ s \ t, g i =
      f e * ∏ i ∈ s.erase e, (f i + g i) := by
  have hs : s = insert e (s.erase e) := (Finset.insert_erase he).symm
  have hn : e ∉ s.erase e := Finset.notMem_erase e s
  set s' := s.erase e
  rw [hs, Finset.sum_filter, Finset.sum_powerset_insert hn]
  have h1 : ∑ t ∈ s'.powerset, (if e ∈ t then (∏ i ∈ t, f i) * ∏ i ∈ insert e s' \ t, g i else 0)
      = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have : e ∉ t := fun h => hn (Finset.mem_powerset.1 ht h)
    simp [this]
  rw [h1, zero_add, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have het : e ∉ t := fun h => hn (Finset.mem_powerset.1 ht h)
  rw [if_pos (Finset.mem_insert_self e t), Finset.prod_insert het, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hn]
  ring

theorem betaExpect_mem (a b : ℝ) (h : ℝ → ℝ) (h0 : ∀ z, 0 ≤ h z) (h1 : ∀ z, h z ≤ 1) :
    0 ≤ betaExpect a b h ∧ betaExpect a b h ≤ 1 := by
  unfold betaExpect
  set g : ℝ → ℝ := fun z => z ^ (a - 1) * (1 - z) ^ (b - 1) with hg
  have gnn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ g z := fun z hz =>
    mul_nonneg (Real.rpow_nonneg hz.1 _) (Real.rpow_nonneg (by linarith [hz.2]) _)
  have hB : 0 ≤ betaFn a b := by
    unfold betaFn
    exact intervalIntegral.integral_nonneg zero_le_one gnn
  have dnn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b :=
    fun z hz => div_nonneg (gnn z hz) hB
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun z hz => mul_nonneg (h0 z) (dnn z hz), ?_⟩
  by_cases hB0 : betaFn a b = 0
  · simp [hB0]
  have hgi : IntervalIntegrable g volume 0 1 := by
    by_contra hni
    exact hB0 (by unfold betaFn; exact intervalIntegral.integral_undef hni)
  have hdi : IntervalIntegrable (fun z => z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b) volume 0 1 :=
    hgi.div_const _
  have hd1 : ∫ z in (0 : ℝ)..1, z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b = 1 := by
    rw [intervalIntegral.integral_div]
    exact div_self hB0
  by_cases hi : IntervalIntegrable (fun z => h z * (z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b))
      volume 0 1
  · calc ∫ z in (0 : ℝ)..1, h z * (z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b)
        ≤ ∫ z in (0 : ℝ)..1, z ^ (a - 1) * (1 - z) ^ (b - 1) / betaFn a b := by
          refine intervalIntegral.integral_mono_on zero_le_one hi hdi fun z hz => ?_
          have := dnn z hz
          nlinarith [h1 z]
      _ = 1 := hd1
  · rw [intervalIntegral.integral_undef hi]; exact zero_le_one

end SecondBestMatch.INFRAQ

open SecondBestMatch SecondBestMatch.INFRANF SecondBestMatch.INFRAQ in
theorem solution {B S : Type*} [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank)
    (α : ℝ) (hα : 0 ≤ α) (t : Profile B S) :
    (∀ e, 0 ≤ retainProb m rank α e t ∧ retainProb m rank α e t ≤ 1) ∧
      (∀ M, 0 ≤ qAlpha m rank α t M) ∧
      (∀ M, M ∉ m.family → qAlpha m rank α t M = 0) ∧
      ∑ M ∈ m.family, qAlpha m rank α t M = 1 ∧
      ∀ e, edgeProb m (qAlpha m rank α) t e = retainProb m rank α e t := by
  classical
  have hv := hm.1
  set s := firstBest m rank t with hs
  have hsF : s ∈ m.family := (tbm_spec m rank hv hrank _).1
  have hsubF : ∀ M, M ⊆ s → M ∈ m.family := fun M hM => hv.family_downward s hsF M hM
  have hlam : ∀ e, 0 ≤ retainProb m rank α e t ∧ retainProb m rank α e t ≤ 1 := by
    intro e
    unfold retainProb
    split_ifs with he
    · apply betaExpect_mem
      · intro z; exact div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · intro z
        refine div_le_one_of_le₀ ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg)
        set F := m.buyerLaw e.1
        set G := m.sellerLaw e.2
        haveI : IsProbabilityMeasure F := (hv.buyerLaw_valid e.1).1
        haveI : IsProbabilityMeasure G := (hv.sellerLaw_valid e.2).1
        set R := Ioc (F.real (Ioi (t.1 e.1))) (F.real (Ici (t.1 e.1))) ×ˢ
          Ioc (G.real (Iio (t.2 e.2))) (G.real (Iic (t.2 e.2)))
        have hR : volume R = ENNReal.ofReal (F.real {t.1 e.1}) * ENNReal.ofReal (G.real {t.2 e.2}) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
          have e1 : F.real (Ici (t.1 e.1)) = F.real {t.1 e.1} + F.real (Ioi (t.1 e.1)) := by
            rw [← Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]
          have e2 : G.real (Iic (t.2 e.2)) = G.real {t.2 e.2} + G.real (Iio (t.2 e.2)) := by
            rw [← Iio_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Iio]
          rw [e1, e2]; ring_nf
        have hle : volume (contractRegion α z (edgeRankRegion m rank e t) ∩ R) ≤ volume R :=
          measure_mono inter_subset_right
        calc (volume (contractRegion α z (edgeRankRegion m rank e t) ∩ R)).toReal
            ≤ (volume R).toReal := ENNReal.toReal_mono (by rw [hR]; finiteness) hle
          _ = F.real {t.1 e.1} * G.real {t.2 e.2} := by
            rw [hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg,
              ENNReal.toReal_ofReal measureReal_nonneg]
    · exact ⟨le_rfl, zero_le_one⟩
  have hq : ∀ M, qAlpha m rank α t M = if M ⊆ s then
      (∏ e ∈ M, retainProb m rank α e t) * ∏ e ∈ s \ M, (1 - retainProb m rank α e t) else 0 := by
    intro M; rfl
  refine ⟨hlam, ?_, ?_, ?_, ?_⟩
  · intro M
    rw [hq]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun e _ => (hlam e).1)
        (Finset.prod_nonneg fun e _ => by linarith [(hlam e).2])
    · exact le_rfl
  · intro M hM
    rw [hq, if_neg (fun h => hM (hsubF M h))]
  · rw [← Finset.sum_subset (s₁ := s.powerset) (fun M hM => hsubF M (Finset.mem_powerset.1 hM))
      (fun M _ hM => by rw [hq, if_neg (fun h => hM (Finset.mem_powerset.2 h))])]
    rw [Finset.sum_congr rfl (fun M hM => by rw [hq, if_pos (Finset.mem_powerset.1 hM)]),
      ← Finset.prod_add]
    simp
  · intro e
    unfold edgeProb
    rw [← Finset.sum_subset (s₁ := s.powerset.filter (fun M => e ∈ M))
      (fun M hM => by
        rw [Finset.mem_filter] at hM ⊢
        exact ⟨hsubF M (Finset.mem_powerset.1 hM.1), hM.2⟩)
      (fun M hM hM' => by
        rw [Finset.mem_filter] at hM hM'
        rw [hq, if_neg (fun h => hM' ⟨Finset.mem_powerset.2 h, hM.2⟩)])]
    rw [Finset.sum_congr rfl (fun M hM => by
      rw [hq, if_pos (Finset.mem_powerset.1 (Finset.mem_filter.1 hM).1)])]
    by_cases he : e ∈ s
    · rw [sum_powerset_mem s _ _ e he]
      simp
    · have : s.powerset.filter (fun M => e ∈ M) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun M hM heM => he (Finset.mem_powerset.1 hM heM)
      rw [this, Finset.sum_empty]
      unfold retainProb
      rw [if_neg he]

