-- Prove2me | solution 1 for SecondBestMatch.edgeRankRegion_downSet
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:35:46.13388+00:00
-- url     : https://prove2.me/submissions/8034b9d2-1258-4be3-8d71-e3129cb227ed

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_04.hex_c4.Def_SecondBestMatch_edgeRankRegion
import Definitions.hex_63.hex_f4.Def_SecondBestMatch_LibQ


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

open SecondBestMatch SecondBestMatch.INFRANF in
theorem solution {B S : Type*} [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank)
    (e : B × S) (t : Profile B S) : IsRankDownSet (edgeRankRegion m rank e t) := by
  have hv := hm.1
  haveI hBp : IsProbabilityMeasure (m.buyerLaw e.1) := (hv.buyerLaw_valid e.1).1
  haveI hSp : IsProbabilityMeasure (m.sellerLaw e.2) := (hv.sellerLaw_valid e.2).1
  refine ⟨?_, fun p hp => hp.1, ?_⟩
  · unfold edgeRankRegion
    refine (measurableSet_Ioo.prod measurableSet_Ioo).inter ?_
    have hg : Measurable (fun p : ℝ × ℝ =>
        updateSeller (updateBuyer t e.1 (buyerQuantile (m.buyerLaw e.1) p.1)) e.2
          (sellerQuantile (m.sellerLaw e.2) p.2)) := by
      show Measurable (fun p : ℝ × ℝ =>
        (Function.update t.1 e.1 (buyerQuantile (m.buyerLaw e.1) p.1),
          Function.update t.2 e.2 (sellerQuantile (m.sellerLaw e.2) p.2)))
      exact ((measurable_update t.1).comp
          ((Bridge.measurable_buyerQuantile _).comp measurable_fst)).prodMk
        ((measurable_update t.2).comp ((Bridge.measurable_sellerQuantile _).comp measurable_snd))
    exact hg (measurableSet_mem_firstBest m rank hv hrank e)
  · intro ρ σ ρ' σ' hD h0 h1 h2 h3
    obtain ⟨⟨hρ, hσ⟩, he⟩ := hD
    have hρ' : ρ' ∈ Ioo (0 : ℝ) 1 := ⟨h0, lt_of_le_of_lt h1 hρ.2⟩
    have hσ' : σ' ∈ Ioo (0 : ℝ) 1 := ⟨h2, lt_of_le_of_lt h3 hσ.2⟩
    refine ⟨⟨hρ', hσ'⟩, ?_⟩
    set s := updateSeller (updateBuyer t e.1 (buyerQuantile (m.buyerLaw e.1) ρ)) e.2
      (sellerQuantile (m.sellerLaw e.2) σ) with hs
    have hQb : buyerQuantile (m.buyerLaw e.1) ρ ≤ buyerQuantile (m.buyerLaw e.1) ρ' :=
      Bridge.buyerQuantile_anti _ hρ' hρ h1
    have hQs : sellerQuantile (m.sellerLaw e.2) σ' ≤ sellerQuantile (m.sellerLaw e.2) σ :=
      Bridge.sellerQuantile_mono _ hσ' hσ h3
    have e1 : updateSeller (updateBuyer t e.1 (buyerQuantile (m.buyerLaw e.1) ρ')) e.2
        (sellerQuantile (m.sellerLaw e.2) σ) = updateBuyer s e.1 (buyerQuantile (m.buyerLaw e.1) ρ') := by
      simp [hs, updateSeller, updateBuyer]
    have hfb1 := firstBest_buyer_mono m rank hv hrank s e.1 (buyerQuantile (m.buyerLaw e.1) ρ')
      ⟨e, he, rfl⟩ (by simpa [hs, updateSeller, updateBuyer] using hQb)
    set s' := updateBuyer s e.1 (buyerQuantile (m.buyerLaw e.1) ρ') with hs'
    have he' : e ∈ firstBest m rank s' := by rw [hfb1]; exact he
    have e2 : updateSeller (updateBuyer t e.1 (buyerQuantile (m.buyerLaw e.1) ρ')) e.2
        (sellerQuantile (m.sellerLaw e.2) σ') = updateSeller s' e.2 (sellerQuantile (m.sellerLaw e.2) σ') := by
      simp [hs', hs, updateSeller, updateBuyer]
    have hfb2 := firstBest_seller_mono m rank hv hrank s' e.2 (sellerQuantile (m.sellerLaw e.2) σ')
      ⟨e, he', rfl⟩ (by simpa [hs', hs, updateSeller, updateBuyer] using hQs)
    rw [e2, hfb2]; exact he'

