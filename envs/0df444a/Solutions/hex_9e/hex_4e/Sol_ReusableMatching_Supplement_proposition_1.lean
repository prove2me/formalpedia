-- Prove2me | solution 1 for ReusableMatching.Supplement.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:05:58.628484+00:00
-- url     : https://prove2.me/submissions/f6d4e8f2-aa6b-4216-a2d6-b899ef763ae2

import Mathlib
import Definitions.hex_c5.hex_4f.Def_ReusableMatching_Supplement_OCRRun

open ReusableMatching
open ReusableMatching.Supplement

set_option autoImplicit false

/-- **Proposition 1** of Delong et al., arXiv:2110.07084v2, p.16 (analysis pp.18–22): Algorithm 2
is a `1/32`-OCR algorithm in the sense of Definition 1.

This is the full four-case inequality (8), for every finite offline vertex set, every rental
duration `d ≥ 1`, every sequence of nonempty proposals of cardinality at most two, every round,
and every vertex.

**Formalization Note.** `none` represents the paper's `prev = -∞`; it belongs to the uncorrelated
case.  All probabilities are exact finite averages over Algorithm 2's fresh fair coins. -/
theorem solution {V : Type*} [Fintype V] [LinearOrder V]
    (d : ℕ) (hd : 1 ≤ d) (Q : List (Proposal V)) (hQ : IsOCRSequence Q) :
    IsGammaOCR d Q (1 / 32 : ℝ) := by
      classical
      -- selection function
      obtain ⟨selF, hselF⟩ : ∃ selF : Proposal V → OCRCoins → (V → OCRStatus) → Option V,
          ∀ q c τ, selF q c τ = (match orderedProposal q with
            | [] => none
            | [i] => some i
            | i1 :: i2 :: _ =>
              if c.sender then bitVertex [i1, i2] c.first else
              match bitVertex [i1, i2] c.second with
              | none => bitVertex [i1, i2] c.first
              | some i => match τ i with
                | .selected => bitVertex [i1, i2] (!c.second)
                | .notSelected => bitVertex [i1, i2] c.second
                | .unknown => bitVertex [i1, i2] c.first) := ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨wsC, hwsC⟩ : ∃ wsC : Proposal V → OCRCoins → V → OCRStatus,
          ∀ q c v, wsC q c v = (match orderedProposal q with
            | [i1, i2] => if c.sender ∧ bitVertex [i1, i2] c.second = some v then
                (if c.second = c.first then .selected else .notSelected) else .unknown
            | _ => .unknown) := ⟨_, fun _ _ _ => rfl⟩
      have hstep : ∀ (s : OCRState V) (q : Proposal V) (c : OCRCoins),
          (ocrStep d s q c).round = s.round + 1 ∧
          (ocrStep d s q c).matchedAt = s.matchedAt ++
            [match selF q c (fun v => s.tau v s.round) with
              | some i => if ocrAvailable d s i then some i else none
              | none => none] ∧
          ∀ v t, (ocrStep d s q c).tau v t =
            if v ∈ q.vertices ∧ s.round < t ∧ t < s.round + d then wsC q c v else s.tau v t := by
        intro s q c
        have hsorted : (orderedProposal q).Nodup := Finset.sort_nodup _ _
        have hmem : ∀ v, v ∈ orderedProposal q ↔ v ∈ q.vertices := fun v => Finset.mem_sort _
        have hlen : (orderedProposal q).length = q.vertices.card := Finset.length_sort _
        have hc := q.card_le_two
        rw [hselF]
        unfold ocrStep
        simp only [hwsC]
        generalize orderedProposal q = xs at hsorted hmem hlen
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
        · simp only [List.not_mem_nil, false_iff] at hmem
          refine ⟨rfl, rfl, fun v t => ?_⟩
          simp [advanceOCR, hmem]
        · simp only [List.mem_singleton] at hmem
          refine ⟨rfl, rfl, fun v t => ?_⟩
          simp only [advanceOCR, setTauInterval, ← hmem]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hab : a ≠ b := by simpa using hsorted
          have hba : b ≠ a := hab.symm
          cases c with
          | mk cs cf cm =>
          cases cs <;> cases cf <;> cases cm <;> refine ⟨rfl, rfl, fun v t => ?_⟩ <;>
            simp [advanceOCR, setTauInterval, ← hmem, bitVertex] <;>
            by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
        · simp at hlen; omega
      have hprevS : ∀ v r, previousOccurrence Q v (r+1) =
          if v ∈ proposalAt Q r then some r else previousOccurrence Q v r := by
        intro v r
        unfold previousOccurrence
        simp only [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h1 h2 h3 h3
        · simp only [Option.some.injEq]
          apply le_antisymm
          · apply Finset.max'_le
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hy
            omega
          · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
        all_goals first | rfl | (exfalso; simp_all)
      have hprevSome : ∀ v r r', previousOccurrence Q v r = some r' →
          r' < r ∧ v ∈ proposalAt Q r' ∧ ∀ u, r' < u → u < r → v ∉ proposalAt Q u := by
        intro v r r' h
        unfold previousOccurrence at h
        simp only at h
        split_ifs at h with hne
        cases h
        have hm := Finset.max'_mem _ hne
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨hm.1, hm.2, fun u hu1 hu2 hu3 => ?_⟩
        have := Finset.le_max' ((Finset.range r).filter (fun t => v ∈ proposalAt Q t)) u (Finset.mem_filter.2 ⟨Finset.mem_range.2 hu2, hu3⟩)
        omega
      have hprevNone : ∀ v r, previousOccurrence Q v r = none → ∀ u < r, v ∉ proposalAt Q u := by
        intro v r h u hu hv
        unfold previousOccurrence at h
        simp only at h
        split_ifs at h with hne
        exact hne ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, hv⟩⟩
      set n := Q.length with hn
      obtain ⟨qAt, hqAt⟩ : ∃ qAt : ℕ → Proposal V, ∀ r, qAt r = (Q[r]?).getD ⟨∅, by simp⟩ :=
        ⟨_, fun _ => rfl⟩
      have hqAtv : ∀ r, (qAt r).vertices = proposalAt Q r := by
        intro r; rw [hqAt]; unfold proposalAt
        cases Q[r]? <;> rfl
      have hqAtlt : ∀ r (h : r < n), qAt r = Q[r] := by
        intro r h; rw [hqAt]; simp [List.getElem?_eq_getElem h]
      obtain ⟨cAt, hcAt⟩ : ∃ cAt : (Fin n → OCRCoins) → ℕ → OCRCoins,
          ∀ ω r, cAt ω r = if h : r < n then ω ⟨r, h⟩ else default := ⟨_, fun _ _ => rfl⟩
      obtain ⟨tauF, htauF⟩ : ∃ tauF : (Fin n → OCRCoins) → V → ℕ → ℕ → OCRStatus,
          ∀ ω v r u, tauF ω v r u = (match previousOccurrence Q v r with
            | some r' => if u < r' + d then wsC (qAt r') (cAt ω r') v else .unknown
            | none => .unknown) := ⟨_, fun _ _ _ _ => rfl⟩
      obtain ⟨selAt, hselAt⟩ : ∃ selAt : (Fin n → OCRCoins) → ℕ → Option V,
          ∀ ω u, selAt ω u = selF (qAt u) (cAt ω u) (fun v => tauF ω v u u) := ⟨_, fun _ _ => rfl⟩
      obtain ⟨dec, hdec⟩ : ∃ dec : (Fin n → OCRCoins) → List (Option V) → ℕ → Option V,
          ∀ ω L u, dec ω L u = (match selAt ω u with
            | some v => if (∀ t < u, L[t]? = some (some v) → t + d ≤ u) then some v else none
            | none => none) := ⟨_, fun _ _ _ => rfl⟩
      have hinv : ∀ ω : Fin n → OCRCoins, ∀ k r (s : OCRState V), r + k = n →
          (s.round = r ∧ s.matchedAt.length = r ∧ (∀ v u, r ≤ u → s.tau v u = tauF ω v r u) ∧
            ∀ u < r, s.matchedAt[u]? = some (dec ω s.matchedAt u)) →
          let s' := ocrRunList d s (Q.drop r) ((List.ofFn ω).drop r)
          (s'.round = n ∧ s'.matchedAt.length = n ∧
            ∀ u < n, s'.matchedAt[u]? = some (dec ω s'.matchedAt u)) := by
        intro ω k
        induction k with
        | zero =>
          intro r s hrk hs
          simp only [Nat.add_zero] at hrk
          subst hrk
          have h1 : Q.drop n = [] := by simp [hn]
          have h3 : ∀ cs, ocrRunList d s [] cs = s := by intro cs; cases cs <;> rfl
          simp only [h1, h3]
          exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
        | succ k ih =>
          intro r s hrk hs
          have hr : r < n := by omega
          have h1 : Q.drop r = Q[r] :: Q.drop (r+1) := List.drop_eq_getElem_cons hr
          have h2 : (List.ofFn ω).drop r = ω ⟨r, hr⟩ :: (List.ofFn ω).drop (r+1) := by
            rw [List.drop_eq_getElem_cons (by simpa using hr)]
            simp
          simp only [h1, h2]
          unfold ocrRunList
          apply ih (r+1) _ (by omega)
          obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
          obtain ⟨e1, e2, e3⟩ := hstep s Q[r] (ω ⟨r, hr⟩)
          have hq : qAt r = Q[r] := hqAtlt r hr
          have hc : cAt ω r = ω ⟨r, hr⟩ := by rw [hcAt]; simp [hr]
          refine ⟨by rw [e1, hs1], by rw [e2]; simp [hs2], ?_, ?_⟩
          · intro v u hu
            rw [e3, hs1, htauF, hprevS, ← hqAtv, hq]
            by_cases hv : v ∈ Q[r].vertices
            · simp only [hv, true_and, if_true]
              rw [hq, hc]
              by_cases hu2 : u < r + d
              · simp [hu2, show r < u by omega]
              · simp only [hu2, and_false, if_false]
                rw [hs3 v u (by omega), htauF]
                rcases hpv : previousOccurrence Q v r with _ | r'
                · rfl
                · have := (hprevSome v r r' hpv).1
                  simp only
                  rw [if_neg (by omega)]
            · simp only [hv, false_and, if_false]
              rw [hs3 v u (by omega), htauF]
          · intro u hu
            rw [e2]
            have hdec_eq : ∀ L : List (Option V), ∀ x : ℕ, ∀ u ≤ s.matchedAt.length,
                dec ω (s.matchedAt ++ L) u = dec ω s.matchedAt u := by
              intro L x u hu'
              rw [hdec, hdec]
              rcases selAt ω u with _ | v
              · rfl
              · simp only
                congr 1
                apply propext
                apply forall_congr'; intro t; apply forall_congr'; intro ht
                rw [List.getElem?_append_left (by omega)]
            rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
            · rw [List.getElem?_append_left (by omega), hs4 u hu, hdec_eq _ 0 u (by omega)]
            · subst hu
              rw [List.getElem?_append_right (by omega), hs2, Nat.sub_self]
              simp only [List.getElem?_cons_zero, Option.some.injEq]
              rw [hdec_eq _ 0 _ (by omega), hdec, hselAt, hq, hc]
              have hτ : (fun v => s.tau v s.round) = (fun v => tauF ω v u u) := by
                funext v; rw [hs1, hs3 v _ le_rfl]
              rw [hτ]
              rcases selF Q[u] (ω ⟨u, hr⟩) _ with _ | v
              · rfl
              · simp only [ocrAvailable, hs1, hs2]
      have hrun : ∀ ω : Fin n → OCRCoins, (OCRRun d Q ω).matchedAt.length = n ∧
          ∀ u < n, (OCRRun d Q ω).matchedAt[u]? = some (dec ω (OCRRun d Q ω).matchedAt u) := by
        intro ω
        have := hinv ω n 0 (initialOCRState V) (by omega)
          ⟨rfl, rfl, fun v u _ => by
            rw [htauF]; unfold previousOccurrence; simp [initialOCRState], fun u hu => absurd hu (by omega)⟩
        simp only [List.drop_zero] at this
        exact ⟨this.2.1, this.2.2⟩
      have hM : ∀ ω i u, ((OCRRun d Q ω).matchedAt[u]? = some (some i) ↔ u < n ∧ selAt ω u = some i ∧
          ∀ t < u, (OCRRun d Q ω).matchedAt[t]? = some (some i) → t + d ≤ u) := by
        intro ω i u
        obtain ⟨hl, hr⟩ := hrun ω
        by_cases hu : u < n
        · rw [hr u hu, hdec]
          rcases selAt ω u with _ | v
          · simp
          · simp only
            split_ifs with h
            · simp only [Option.some.injEq]
              constructor
              · rintro rfl; exact ⟨hu, rfl, h⟩
              · rintro ⟨-, rfl, -⟩; rfl
            · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_and]
              rintro - rfl; exact h
        · rw [List.getElem?_eq_none (by omega)]
          simp [hu]
      have hselMem : ∀ q c τ i, selF q c τ = some i → i ∈ q.vertices := by
        intro q c τ i h
        rw [hselF] at h
        have hmem : ∀ v, v ∈ orderedProposal q ↔ v ∈ q.vertices := fun v => Finset.mem_sort _
        rw [← hmem]
        generalize orderedProposal q = xs at h
        have hb : ∀ a b : V, ∀ x, bitVertex [a, b] x = some i → i ∈ a :: b :: [] := by
          intro a b x hx
          unfold bitVertex at hx
          cases x <;> simp at hx <;> simp [hx]
        rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp at h
        · simp at h; simp [h]
        · have : ∀ y, y ∈ [a, b] → y ∈ a :: b :: rest := by intro y hy; simp at hy ⊢; tauto
          apply this
          simp only at h
          split_ifs at h
          · exact hb _ _ _ h
          · revert h
            generalize hbs : bitVertex [a, b] c.second = bs
            rcases bs with _ | j
            · exact hb _ _ _
            · simp only
              cases τ j <;> first | exact hb _ _ _ | (intro h; exact hb _ _ _ (hbs.trans h))
      have hselCongr : ∀ q c τ τ', (∀ v ∈ q.vertices, τ v = τ' v) → selF q c τ = selF q c τ' := by
        intro q c τ τ' h
        rw [hselF, hselF]
        have hmem : ∀ v, v ∈ orderedProposal q ↔ v ∈ q.vertices := fun v => Finset.mem_sort _
        simp only [← hmem] at h
        generalize orderedProposal q = xs at h
        rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rfl
        · rfl
        · simp only
          have hb : ∀ x j, bitVertex [a, b] x = some j → τ j = τ' j := by
            intro x j hx; apply h; unfold bitVertex at hx
            cases x <;> simp at hx <;> simp [← hx]
          split_ifs
          · rfl
          · generalize hbs : bitVertex [a, b] c.second = bs
            rcases bs with _ | j
            · rfl
            · simp only; rw [hb _ _ hbs]
      have hagree : ∀ ω ω' : Fin n → OCRCoins, ∀ r, (∀ r' < r, cAt ω r' = cAt ω' r') →
          (∀ v u, u ≤ r → tauF ω v u u = tauF ω' v u u) ∧ (∀ u < r, selAt ω u = selAt ω' u) ∧
          ∀ i u, u < r → ((OCRRun d Q ω).matchedAt[u]? = some (some i) ↔
            (OCRRun d Q ω').matchedAt[u]? = some (some i)) := by
        intro ω ω' r h
        have h1 : ∀ v u, u ≤ r → tauF ω v u u = tauF ω' v u u := by
          intro v u hu
          rw [htauF, htauF]
          rcases hp : previousOccurrence Q v u with _ | r'
          · rfl
          · have := (hprevSome v u r' hp).1
            simp only; rw [h r' (by omega)]
        have h2 : ∀ u < r, selAt ω u = selAt ω' u := by
          intro u hu
          rw [hselAt, hselAt, h u hu]
          congr 1; funext v; exact h1 v u hu.le
        refine ⟨h1, h2, fun i u hu => ?_⟩
        induction u using Nat.strong_induction_on with
        | _ u ih =>
          rw [hM, hM, h2 u hu]
          apply and_congr_right; intro _; apply and_congr_right; intro _
          apply forall_congr'; intro t; apply forall_congr'; intro ht
          rw [ih t ht (by omega)]
      have hcAtUpd : ∀ ω (r : Fin n) c r', cAt (Function.update ω r c) r' =
          if r' = r.val then c else cAt ω r' := by
        intro ω r c r'
        rw [hcAt, hcAt]
        by_cases h : r' = r.val
        · subst h; simp
        · rw [if_neg h]
          split_ifs with h2
          · rw [Function.update_of_ne]; intro h3; apply h; rw [← h3]
          · rfl
      have havg : ∀ (G : (Fin n → OCRCoins) → ℝ) (r : Fin n),
          ∑ ω, ∑ c, G (Function.update ω r c) = 8 * ∑ ω, G ω := by
        intro G r
        let e : (Fin n → OCRCoins) × OCRCoins ≃ (Fin n → OCRCoins) × OCRCoins :=
          { toFun := fun p => (Function.update p.1 r p.2, p.1 r)
            invFun := fun p => (Function.update p.1 r p.2, p.1 r)
            left_inv := fun p => by simp
            right_inv := fun p => by simp }
        have h1 := Equiv.sum_comp e (fun p => G p.1)
        rw [← Fintype.sum_prod_type']
        have h2 : ∑ p : (Fin n → OCRCoins) × OCRCoins, G (Function.update p.1 r p.2) =
            ∑ p : (Fin n → OCRCoins) × OCRCoins, G (e p).1 := rfl
        have hcard8 : Fintype.card OCRCoins = 8 := by rfl
        rw [h2, h1, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        simp [Finset.sum_const, Finset.card_univ, hcard8]
      obtain ⟨flipC, hflipC⟩ : ∃ f : OCRCoins → OCRCoins, ∀ c, f c = ⟨c.sender, !c.first, c.second⟩ :=
        ⟨_, fun _ => rfl⟩
      have hflipInv : ∀ r : Fin n, Function.Involutive
          (fun ω : Fin n → OCRCoins => Function.update ω r (flipC (ω r))) := by
        intro r ω
        simp only [Function.update_self, Function.update_idem, hflipC, Bool.not_not]
        simp
      have hflipSum : ∀ (G : (Fin n → OCRCoins) → ℝ) (r : Fin n),
          ∑ ω, G (Function.update ω r (flipC (ω r))) = ∑ ω, G ω := by
        intro G r
        exact Fintype.sum_equiv (Function.Involutive.toPerm _ (hflipInv r)) _ _ (fun _ => rfl)
      have hcoinSum : ∀ f : OCRCoins → ℝ, ∑ c, f c =
          ∑ s : Bool, ∑ l : Bool, ∑ m : Bool, f ⟨s, l, m⟩ := by
        intro f
        let e : OCRCoins ≃ Bool × Bool × Bool :=
          { toFun := fun c => (c.sender, c.first, c.second)
            invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
            left_inv := fun c => rfl
            right_inv := fun p => rfl }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rfl
      obtain ⟨eS, heS⟩ : ∃ eS : OCRStatus → ℝ, ∀ x, eS x = (match x with
          | .selected => -1 | .notSelected => 1 | .unknown => 0) := ⟨_, fun _ => rfl⟩
      have h8 : ∀ q (a b : V) τ, a ≠ b → orderedProposal q = [a, b] →
          ∑ c, (if selF q c τ = some a then (1:ℝ) else 0) = 4 + eS (τ a) - eS (τ b) ∧
          ∑ c, (if selF q c τ = some b then (1:ℝ) else 0) = 4 + eS (τ b) - eS (τ a) := by
        intro q a b τ hab hq
        have hba : b ≠ a := hab.symm
        simp only [hcoinSum, hselF, hq, Fintype.sum_bool, bitVertex]
        cases ha : τ a <;> cases hb : τ b <;> simp [heS, hab, hba, ha, hb] <;> norm_num
      refine ⟨by norm_num, by norm_num, fun i j hj => ?_⟩
      obtain ⟨Mi, hMi⟩ : ∃ Mi : (Fin n → OCRCoins) → ℕ → Prop,
          ∀ ω u, Mi ω u ↔ (OCRRun d Q ω).matchedAt[u]? = some (some i) := ⟨_, fun _ _ => Iff.rfl⟩
      obtain ⟨Av, hAv⟩ : ∃ Av : (Fin n → OCRCoins) → ℕ → Prop,
          ∀ ω t, Av ω t ↔ ∀ u < t, Mi ω u → u + d ≤ t := ⟨_, fun _ _ => Iff.rfl⟩
      have hMi' : ∀ ω u, Mi ω u ↔ u < n ∧ selAt ω u = some i ∧ Av ω u := by
        intro ω u; rw [hMi, hM, hAv]; simp only [hMi]
      have hAgM : ∀ ω ω' : Fin n → OCRCoins, ∀ r, (∀ r' < r, cAt ω r' = cAt ω' r') →
          (∀ u < r, (Mi ω u ↔ Mi ω' u)) ∧ (∀ t ≤ r, (Av ω t ↔ Av ω' t)) := by
        intro ω ω' r h
        have h1 : ∀ u < r, (Mi ω u ↔ Mi ω' u) := by
          intro u hu; rw [hMi, hMi]; exact (hagree ω ω' r h).2.2 i u hu
        refine ⟨h1, fun t ht => ?_⟩
        rw [hAv, hAv]
        apply forall_congr'; intro u; apply forall_congr'; intro hu
        rw [h1 u (by omega)]
      have hN : (0:ℝ) < Fintype.card (Fin n → OCRCoins) := by exact_mod_cast Fintype.card_pos
      have hDM : ∀ t, deltaMu d Q i t = (∑ ω, if Mi ω t then (1:ℝ) else 0) / Fintype.card (Fin n → OCRCoins) := by
        intro t; unfold deltaMu finiteExpectation; simp only [hMi]; rfl
      have hAP : ∀ t, availableProbability d Q i t =
          (∑ ω, if Av ω t then (1:ℝ) else 0) / Fintype.card (Fin n → OCRCoins) := by
        intro t
        have hpt : ∀ ω, (if Av ω t then (1:ℝ) else 0) =
            1 - ∑ u ∈ (Finset.range t).filter (fun u => t < u + d), (if Mi ω u then (1:ℝ) else 0) := by
          intro ω
          by_cases hA : Av ω t
          · rw [if_pos hA, Finset.sum_eq_zero]; · ring
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu
            rw [if_neg]; intro hm; have := (hAv ω t).1 hA u hu.1 hm; omega
          · rw [if_neg hA]
            rw [hAv] at hA; push Not at hA
            obtain ⟨u0, hu0, hm0, hlt0⟩ := hA
            rw [Finset.sum_eq_single u0]
            · rw [if_pos hm0]; ring
            · intro u hu hne
              simp only [Finset.mem_filter, Finset.mem_range] at hu
              rw [if_neg]; intro hm
              rcases lt_or_gt_of_ne hne with h | h
              · have := (hAv ω u0).1 ((hMi' ω u0).1 hm0).2.2 u h hm; omega
              · have := (hAv ω u).1 ((hMi' ω u).1 hm).2.2 u0 h hm0; omega
            · intro h; exfalso; apply h; simp [hu0, hlt0]
        unfold availableProbability
        simp only [hDM, hpt]
        rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        field_simp
      have hC2 : ∀ t (ht : t < n) k, i ≠ k →
          (orderedProposal (qAt t) = [i, k] ∨ orderedProposal (qAt t) = [k, i]) →
          ∑ ω, (if Mi ω t then (1:ℝ) else 0) = ∑ ω, (if Av ω t then (1:ℝ) else 0) *
            (1/2 + (eS (tauF ω i t t) - eS (tauF ω k t t)) / 8) := by
        intro t ht k hik hq
        have key : ∀ ω c, (if Mi (Function.update ω ⟨t, ht⟩ c) t then (1:ℝ) else 0) =
            (if Av ω t then 1 else 0) *
              (if selF (qAt t) c (fun v => tauF ω v t t) = some i then 1 else 0) := by
          intro ω c
          have hag : ∀ r' < t, cAt (Function.update ω ⟨t, ht⟩ c) r' = cAt ω r' := by
            intro r' hr'; rw [hcAtUpd, if_neg (by simp; omega)]
          have hsel : selAt (Function.update ω ⟨t, ht⟩ c) t = selF (qAt t) c (fun v => tauF ω v t t) := by
            rw [hselAt, hcAtUpd, if_pos rfl]
            congr 1; funext v; exact (hagree _ _ t hag).1 v t le_rfl
          rw [hMi', hsel, (hAgM _ _ t hag).2 t le_rfl]
          by_cases h1 : Av ω t <;> by_cases h2 : selF (qAt t) c (fun v => tauF ω v t t) = some i <;>
            simp [h1, h2, ht]
        have := havg (fun ω => if Mi ω t then (1:ℝ) else 0) ⟨t, ht⟩
        simp only [key, ← Finset.mul_sum] at this
        have h8' : ∀ ω, ∑ c, (if selF (qAt t) c (fun v => tauF ω v t t) = some i then (1:ℝ) else 0) =
            4 + eS (tauF ω i t t) - eS (tauF ω k t t) := by
          intro ω
          rcases hq with hq | hq
          · exact (h8 _ i k _ hik hq).1
          · exact (h8 _ k i _ hik.symm hq).2
        simp only [h8'] at this
        have h2 : ∑ ω, (if Mi ω t then (1:ℝ) else 0) = (1/8) * (8 * ∑ ω, (if Mi ω t then (1:ℝ) else 0)) := by ring
        rw [h2, ← this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        ring
      have hbvInj : ∀ a b : V, a ≠ b → ∀ x y, bitVertex [a, b] x = bitVertex [a, b] y → x = y := by
        intro a b hab x y h
        cases x <;> cases y <;> simp [bitVertex] at h ⊢ <;> exact hab (by rw [h]) |>.elim
      have hbvMem : ∀ a b : V, ∀ x v, bitVertex [a, b] x = some v → v = a ∨ v = b := by
        intro a b x v h; cases x <;> simp [bitVertex] at h <;> simp [h]
      have hordMem : ∀ r a b, orderedProposal (qAt r) = [a, b] → ∀ v, (v ∈ proposalAt Q r ↔ v = a ∨ v = b) := by
        intro r a b h v
        rw [← hqAtv, ← Finset.mem_sort (r := (· ≤ ·)), ← orderedProposal, h]; simp
      have hordNe : ∀ r a b, orderedProposal (qAt r) = [a, b] → a ≠ b := by
        intro r a b h
        have := Finset.sort_nodup (r := (· ≤ ·)) (qAt r).vertices
        rw [← orderedProposal, h] at this; simpa using this
      have htauFormula : ∀ v t r a b ω, previousOccurrence Q v t = some r → t < r + d →
          orderedProposal (qAt r) = [a, b] → tauF ω v t t =
            if (cAt ω r).sender ∧ bitVertex [a, b] (cAt ω r).second = some v then
              (if (cAt ω r).second = (cAt ω r).first then .selected else .notSelected) else .unknown := by
        intro v t r a b ω hp hr hq
        rw [htauF, hp]; simp only; rw [if_pos hr, hwsC, hq]
      have hselSender : ∀ ω r a b, orderedProposal (qAt r) = [a, b] → (cAt ω r).sender = true →
          selAt ω r = bitVertex [a, b] (cAt ω r).first := by
        intro ω r a b hq hs
        rw [hselAt, hselF, hq]; simp [hs]
      have hcAtFlip : ∀ ω (r : Fin n) r', cAt (Function.update ω r (flipC (ω r))) r' =
          if r' = r.val then flipC (cAt ω r') else cAt ω r' := by
        intro ω r r'
        rw [hcAtUpd]
        split_ifs with h
        · subst h; rw [hcAt]; simp
        · rfl
      have hpair : ∀ (F : (Fin n → OCRCoins) → ℝ) (r : Fin n),
          ∑ ω, F ω = (1/2) * ∑ ω, (F ω + F (Function.update ω r (flipC (ω r)))) := by
        intro F r; rw [Finset.sum_add_distrib, hflipSum]; ring
      have hcnt2 : ∀ a b v : V, a ≠ b → (v = a ∨ v = b) →
          ∑ c : OCRCoins, (if c.sender ∧ bitVertex [a, b] c.second = some v then (1:ℝ) else 0) = 2 := by
        intro a b v hab hv
        have hba : b ≠ a := hab.symm
        rw [hcoinSum]; simp only [Fintype.sum_bool, bitVertex]
        rcases hv with rfl | rfl <;> simp [hab, hba] <;> norm_num
      -- T1 core
      have hT1core : ∀ t r ωs ωn, t < n → r < t → t < r + d →
          (∀ u, r < u → u < t → i ∉ proposalAt Q u) → (∀ r', r' ≠ r → cAt ωs r' = cAt ωn r') →
          selAt ωs r = some i → selAt ωn r ≠ some i →
          (Av ωs t → Av ωn t) ∧ (Av ωs r → Av ωn t ∧ ¬ Av ωs t) := by
        intro t r ωs ωn ht hrt htr hnot hag hs hn
        have hag' : ∀ r' < r, cAt ωs r' = cAt ωn r' := fun r' h => hag r' (by omega)
        have hAvn : (∀ u < r, Mi ωn u → u + d ≤ t) → Av ωn t := by
          intro h; rw [hAv]; intro u hu hm
          rcases lt_trichotomy u r with h1 | h1 | h1
          · exact h u h1 hm
          · subst h1; exact absurd ((hMi' _ _).1 hm).2.1 hn
          · exfalso; apply hnot u h1 hu
            rw [← hqAtv]; exact hselMem _ _ _ _ (by rw [← hselAt]; exact ((hMi' _ _).1 hm).2.1)
        constructor
        · intro hA; apply hAvn; intro u hu hm
          exact (hAv ωs t).1 hA u (by omega) (((hAgM _ _ r hag').1 u hu).2 hm)
        · intro hA
          refine ⟨hAvn (fun u hu hm => ?_), fun hA2 => ?_⟩
          · have := (hAv ωs r).1 hA u hu (((hAgM _ _ r hag').1 u hu).2 hm); omega
          · have hm : Mi ωs r := (hMi' _ _).2 ⟨by omega, hs, hA⟩
            have := (hAv ωs t).1 hA2 r hrt hm; omega
      have hT2core : ∀ t r k ωs ωn, t < n → r < t → t < r + d → k ≠ i →
          (∀ r', r' ≠ r → cAt ωs r' = cAt ωn r') → selAt ωs r = some k →
          (∀ u, r < u → u < t → selAt ωs u = selAt ωn u) → Av ωn t → Av ωs t := by
        intro t r k ωs ωn ht hrt htr hki hag hs hsel hA
        have hag' : ∀ r' < r, cAt ωs r' = cAt ωn r' := fun r' h => hag r' (by omega)
        rw [hAv]; intro u hu hm
        by_contra hlt; push Not at hlt
        rcases lt_trichotomy u r with h1 | h1 | h1
        · have := (hAv ωn t).1 hA u hu (((hAgM _ _ r hag').1 u h1).1 hm); omega
        · subst h1; have := ((hMi' _ _).1 hm).2.1; rw [hs] at this
          exact hki (Option.some.inj this)
        · obtain ⟨hun, hsu, hAu⟩ := (hMi' _ _).1 hm
          by_cases hAn : Av ωn u
          · have := (hAv ωn t).1 hA u hu ((hMi' _ _).2 ⟨hun, by rw [← hsel u h1 hu]; exact hsu, hAn⟩)
            omega
          · rw [hAv] at hAn; push Not at hAn
            obtain ⟨u', hu', hm', hlt'⟩ := hAn
            have h2 := (hAv ωn t).1 hA u' (by omega) hm'
            have h3 : u' < r := by omega
            have := (hAv ωs u).1 hAu u' hu' (((hAgM _ _ r hag').1 u' h3).2 hm')
            omega
      have hSvSum : ∀ (r : ℕ) (hr : r < n) (P : OCRCoins → Prop) [DecidablePred P] (t : ℕ), t ≤ r →
          ∑ ω, (if P (cAt ω r) then (1:ℝ) else 0) * (if Av ω t then (1:ℝ) else 0) =
            (1/8) * (∑ c, if P c then (1:ℝ) else 0) * ∑ ω, (if Av ω t then (1:ℝ) else 0) := by
        intro r hr P _ t htr
        have := havg (fun ω => (if P (cAt ω r) then (1:ℝ) else 0) * (if Av ω t then (1:ℝ) else 0)) ⟨r, hr⟩
        have hk : ∀ ω c, (fun ω => (if P (cAt ω r) then (1:ℝ) else 0) * (if Av ω t then (1:ℝ) else 0))
            (Function.update ω ⟨r, hr⟩ c) = (if P c then (1:ℝ) else 0) * (if Av ω t then (1:ℝ) else 0) := by
          intro ω c
          have hag : ∀ r' < r, cAt (Function.update ω ⟨r, hr⟩ c) r' = cAt ω r' := by
            intro r' hr'; rw [hcAtUpd, if_neg (by simp; omega)]
          simp only
          rw [hcAtUpd, if_pos rfl]
          by_cases h1 : Av ω t
          · rw [if_pos h1, if_pos (((hAgM _ _ r hag).2 t htr).2 h1)]
          · rw [if_neg h1, if_neg (fun h => h1 (((hAgM _ _ r hag).2 t htr).1 h))]
        simp only [hk, ← Finset.sum_mul] at this
        rw [← Finset.mul_sum] at this
        linarith
      have he1 : eS .selected = -1 := by rw [heS]
      have he2 : eS .notSelected = 1 := by rw [heS]
      have he3 : eS .unknown = 0 := by rw [heS]
      have hT1 : ∀ t r a b, t < n → previousOccurrence Q i t = some r → t < r + d →
          orderedProposal (qAt r) = [a, b] →
          (1/8) * ∑ ω, (if Av ω r then (1:ℝ) else 0) ≤
            ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) := by
        intro t r a b ht hp htr hq
        obtain ⟨hrt, hir, hnot⟩ := hprevSome i t r hp
        have hab := hordNe r a b hq
        have hiab : i = a ∨ i = b := (hordMem r a b hq i).1 hir
        have hrn : r < n := by omega
        obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → OCRCoins) → (Fin n → OCRCoins),
            ∀ ω, φ ω = Function.update ω ⟨r, hrn⟩ (flipC (ω ⟨r, hrn⟩)) := ⟨_, fun _ => rfl⟩
        have hφc : ∀ ω r', cAt (φ ω) r' = if r' = r then flipC (cAt ω r') else cAt ω r' := by
          intro ω r'; rw [hφ]; exact hcAtFlip ω ⟨r, hrn⟩ r'
        have hagφ : ∀ ω r', r' ≠ r → cAt ω r' = cAt (φ ω) r' := by
          intro ω r' h; rw [hφc, if_neg h]
        have hAvφ : ∀ ω, Av ω r ↔ Av (φ ω) r := fun ω =>
          (hAgM ω (φ ω) r (fun r' h => hagφ ω r' (by omega))).2 r le_rfl
        have hpt : ∀ ω, (if (cAt ω r).sender = true ∧ bitVertex [a, b] (cAt ω r).second = some i
            then (1:ℝ) else 0) * (if Av ω r then (1:ℝ) else 0) ≤
            (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) +
            (if Av (φ ω) t then (1:ℝ) else 0) * eS (tauF (φ ω) i t t) := by
          intro ω
          have hc' : cAt (φ ω) r = flipC (cAt ω r) := by rw [hφc, if_pos rfl]
          have hf1 := htauFormula i t r a b ω hp htr hq
          have hf2 := htauFormula i t r a b (φ ω) hp htr hq
          rw [hc', hflipC] at hf2
          simp only at hf2
          by_cases hsv : (cAt ω r).sender = true ∧ bitVertex [a, b] (cAt ω r).second = some i
          · rw [if_pos hsv]; rw [if_pos hsv] at hf1; rw [if_pos hsv] at hf2
            have hsel1 := hselSender ω r a b hq hsv.1
            have hsel2 := hselSender (φ ω) r a b hq (by rw [hc', hflipC]; exact hsv.1)
            rw [hc', hflipC] at hsel2; simp only at hsel2
            have hagφ' : ∀ r', r' ≠ r → cAt ω r' = cAt (φ ω) r' := hagφ ω
            by_cases hfs : (cAt ω r).second = (cAt ω r).first
            · rw [if_pos hfs] at hf1
              rw [if_neg (by rw [hfs]; exact fun h => Bool.not_ne_self _ h.symm)] at hf2
              obtain ⟨c1, c2⟩ := hT1core t r ω (φ ω) ht hrt htr hnot hagφ'
                (by rw [hsel1, ← hfs, hsv.2])
                (by rw [hsel2]; intro h; have := hbvInj a b hab _ _ (h.trans hsv.2.symm)
                    rw [hfs] at this; exact Bool.not_ne_self _ this)
              rw [hf1, hf2, he1, he2]
              by_cases x1 : Av ω r
              · obtain ⟨y1, y2⟩ := c2 x1; simp only [if_pos x1, if_pos y1, if_neg y2]; norm_num
              · by_cases x2 : Av ω t
                · simp only [if_neg x1, if_pos x2, if_pos (c1 x2)]; norm_num
                · simp only [if_neg x1, if_neg x2]; split_ifs <;> norm_num
            · rw [if_neg hfs] at hf1
              rw [if_pos (Bool.eq_not_of_ne hfs)] at hf2
              obtain ⟨c1, c2⟩ := hT1core t r (φ ω) ω ht hrt htr hnot (fun r' h => (hagφ' r' h).symm)
                (by rw [hsel2, ← Bool.eq_not_of_ne hfs, hsv.2])
                (by rw [hsel1]; intro h; exact hfs (hbvInj a b hab _ _ (h.trans hsv.2.symm)).symm)
              rw [hf1, hf2, he1, he2]
              have h3 := hAvφ ω
              by_cases x1 : Av ω r
              · obtain ⟨y1, y2⟩ := c2 (h3.1 x1); simp only [if_pos x1, if_pos y1, if_neg y2]; norm_num
              · by_cases x2 : Av (φ ω) t
                · simp only [if_neg x1, if_pos x2, if_pos (c1 x2)]; norm_num
                · simp only [if_neg x1, if_neg x2]; split_ifs <;> norm_num
          · rw [if_neg hsv]; rw [if_neg hsv] at hf1; rw [if_neg hsv] at hf2
            rw [hf1, hf2, he3]; simp
        have hS := hSvSum r hrn (fun c => c.sender = true ∧ bitVertex [a, b] c.second = some i) r le_rfl
        rw [hcnt2 a b i hab hiab] at hS
        have hP := hpair (fun ω => (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t)) ⟨r, hrn⟩
        simp only [← hφ] at hP
        rw [hP]
        have : ∑ ω, (if (cAt ω r).sender = true ∧ bitVertex [a, b] (cAt ω r).second = some i
            then (1:ℝ) else 0) * (if Av ω r then (1:ℝ) else 0) ≤ ∑ ω, ((if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) +
            (if Av (φ ω) t then (1:ℝ) else 0) * eS (tauF (φ ω) i t t)) :=
          Finset.sum_le_sum (fun ω _ => hpt ω)
        linarith
      have hwsFlip : ∀ q (a b : V) c v, orderedProposal q = [a, b] → bitVertex [a, b] c.second ≠ some v →
          wsC q (flipC c) v = wsC q c v := by
        intro q a b c v hq hne
        rw [hwsC, hwsC, hq, hflipC]; simp only
        rw [if_neg (fun h => hne h.2), if_neg (fun h => hne h.2)]
      have hT2 : ∀ t k, t < n → k ≠ i →
          ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω k t t) ≤ 0 := by
        intro t k ht hki
        have hzero : (∀ ω, tauF ω k t t = .unknown) →
            ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω k t t) ≤ 0 := by
          intro h; simp [h, he3]
        rcases hp : previousOccurrence Q k t with _ | r
        · apply hzero; intro ω; rw [htauF, hp]
        obtain ⟨hrt, hkr, hnot⟩ := hprevSome k t r hp
        by_cases htr : t < r + d
        swap
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_neg htr]
        rcases hxs : orderedProposal (qAt r) with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
        swap
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
        have hab := hordNe r a b hxs
        have hrn : r < n := by omega
        obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → OCRCoins) → (Fin n → OCRCoins),
            ∀ ω, φ ω = Function.update ω ⟨r, hrn⟩ (flipC (ω ⟨r, hrn⟩)) := ⟨_, fun _ => rfl⟩
        have hφc : ∀ ω r', cAt (φ ω) r' = if r' = r then flipC (cAt ω r') else cAt ω r' := by
          intro ω r'; rw [hφ]; exact hcAtFlip ω ⟨r, hrn⟩ r'
        have hagφ : ∀ ω r', r' ≠ r → cAt ω r' = cAt (φ ω) r' := by
          intro ω r' h; rw [hφc, if_neg h]
        have hselEq : ∀ ω, bitVertex [a, b] (cAt ω r).second = some k →
            ∀ u, r < u → u < t → selAt ω u = selAt (φ ω) u := by
          intro ω hbk u hu1 hu2
          rw [hselAt, hselAt, ← hagφ ω u (by omega)]
          apply hselCongr
          intro v hv
          rw [hqAtv] at hv
          have hvk : v ≠ k := fun h => hnot u hu1 hu2 (h ▸ hv)
          show tauF ω v u u = tauF (φ ω) v u u
          rw [htauF, htauF]
          rcases hp2 : previousOccurrence Q v u with _ | r''
          · rfl
          simp only
          by_cases hr'' : r'' = r
          · subst hr''
            rw [hφc, if_pos rfl, hwsFlip _ a b _ v hxs (by rw [hbk]; intro h; exact hvk (Option.some.inj h).symm)]
          · rw [← hagφ ω r'' hr'']
        have hpt : ∀ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω k t t) +
            (if Av (φ ω) t then (1:ℝ) else 0) * eS (tauF (φ ω) k t t) ≤ 0 := by
          intro ω
          have hc' : cAt (φ ω) r = flipC (cAt ω r) := by rw [hφc, if_pos rfl]
          have hf1 := htauFormula k t r a b ω hp htr hxs
          have hf2 := htauFormula k t r a b (φ ω) hp htr hxs
          rw [hc', hflipC] at hf2
          simp only at hf2
          have hagφ' : ∀ r', r' ≠ r → cAt ω r' = cAt (φ ω) r' := hagφ ω
          by_cases hsv : (cAt ω r).sender = true ∧ bitVertex [a, b] (cAt ω r).second = some k
          · rw [if_pos hsv] at hf1; rw [if_pos hsv] at hf2
            have hsel1 := hselSender ω r a b hxs hsv.1
            have hsel2 := hselSender (φ ω) r a b hxs (by rw [hc', hflipC]; exact hsv.1)
            rw [hc', hflipC] at hsel2; simp only at hsel2
            have hbk2 : bitVertex [a, b] (cAt (φ ω) r).second = some k := by
              rw [hc', hflipC]; exact hsv.2
            by_cases hfs : (cAt ω r).second = (cAt ω r).first
            · rw [if_pos hfs] at hf1
              rw [if_neg (by rw [hfs]; exact fun h => Bool.not_ne_self _ h.symm)] at hf2
              have c1 := hT2core t r k ω (φ ω) ht hrt htr hki hagφ'
                (by rw [hsel1, ← hfs, hsv.2]) (hselEq ω hsv.2)
              rw [hf1, hf2, he1, he2]
              by_cases x2 : Av (φ ω) t
              · simp only [if_pos x2, if_pos (c1 x2)]; norm_num
              · simp only [if_neg x2]; split_ifs <;> norm_num
            · rw [if_neg hfs] at hf1
              rw [if_pos (Bool.eq_not_of_ne hfs)] at hf2
              have c1 := hT2core t r k (φ ω) ω ht hrt htr hki (fun r' h => (hagφ' r' h).symm)
                (by rw [hsel2, ← Bool.eq_not_of_ne hfs, hsv.2])
                (fun u h1 h2 => (hselEq ω hsv.2 u h1 h2).symm)
              rw [hf1, hf2, he1, he2]
              by_cases x2 : Av ω t
              · simp only [if_pos x2, if_pos (c1 x2)]; norm_num
              · simp only [if_neg x2]; split_ifs <;> norm_num
          · rw [if_neg hsv] at hf1; rw [if_neg hsv] at hf2
            rw [hf1, hf2, he3]; simp
        have hP := hpair (fun ω => (if Av ω t then (1:ℝ) else 0) * eS (tauF ω k t t)) ⟨r, hrn⟩
        simp only [← hφ] at hP
        rw [hP]
        have := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
        simp only [Finset.sum_const_zero] at this
        linarith
      have hcardle : ∀ t, (proposalAt Q t).card ≤ 2 := by
        intro t; rw [← hqAtv]; exact (qAt t).card_le_two
      have hordLen : ∀ t, (orderedProposal (qAt t)).length = (proposalAt Q t).card := by
        intro t; rw [← hqAtv]; exact Finset.length_sort _
      have hordMem' : ∀ t v, v ∈ orderedProposal (qAt t) ↔ v ∈ proposalAt Q t := by
        intro t v; rw [← hqAtv]; exact Finset.mem_sort _
      have hTwo : ∀ t, i ∈ proposalAt Q t → (proposalAt Q t).card = 2 →
          ∃ k, i ≠ k ∧ (orderedProposal (qAt t) = [i, k] ∨ orderedProposal (qAt t) = [k, i]) := by
        intro t hi h2
        have hl := hordLen t; rw [h2] at hl
        rcases hxs : orderedProposal (qAt t) with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
        all_goals rw [hxs] at hl; simp at hl
        have hab := hordNe t a b hxs
        have := (hordMem' t i).2 hi; rw [hxs] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact ⟨b, hab, Or.inl rfl⟩
        · exact ⟨a, hab.symm, Or.inr rfl⟩
      have hAvNN : ∀ t, 0 ≤ ∑ ω, (if Av ω t then (1:ℝ) else 0) :=
        fun t => Finset.sum_nonneg (fun ω _ => by split_ifs <;> norm_num)
      have hMNN : ∀ t, 0 ≤ ∑ ω, (if Mi ω t then (1:ℝ) else 0) :=
        fun t => Finset.sum_nonneg (fun ω _ => by split_ifs <;> norm_num)
      have hLB : ∀ t, t < n → i ∈ proposalAt Q t → (proposalAt Q t).card = 2 → ∀ X : ℝ,
          X ≤ ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) →
          (1/2) * ∑ ω, (if Av ω t then (1:ℝ) else 0) + (1/8) * X ≤ ∑ ω, (if Mi ω t then (1:ℝ) else 0) := by
        intro t ht hi h2 X hX
        obtain ⟨k, hik, hq⟩ := hTwo t hi h2
        rw [hC2 t ht k hik hq]
        have h3 := hT2 t k ht hik.symm
        have : ∑ ω, (if Av ω t then (1:ℝ) else 0) * (1/2 + (eS (tauF ω i t t) - eS (tauF ω k t t)) / 8) =
            (1/2) * ∑ ω, (if Av ω t then (1:ℝ) else 0) +
            (1/8) * ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) -
            (1/8) * ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω k t t) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun ω _ => ?_); ring
        rw [this]; linarith
      have hT1nn : ∀ t, t < n → 0 ≤ ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) := by
        intro t ht
        have hzero : (∀ ω, tauF ω i t t = .unknown) →
            0 ≤ ∑ ω, (if Av ω t then (1:ℝ) else 0) * eS (tauF ω i t t) := by
          intro h; simp [h, he3]
        rcases hp : previousOccurrence Q i t with _ | r
        · apply hzero; intro ω; rw [htauF, hp]
        by_cases htr : t < r + d
        swap
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_neg htr]
        rcases hxs : orderedProposal (qAt r) with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
        · have := hT1 t r a b ht hp htr hxs
          have := hAvNN r
          linarith
        · apply hzero; intro ω; rw [htauF, hp]; simp only; rw [if_pos htr, hwsC, hxs]
      have hSingle : ∀ t, t < n → i ∈ proposalAt Q t → (proposalAt Q t).card = 1 →
          ∑ ω, (if Mi ω t then (1:ℝ) else 0) = ∑ ω, (if Av ω t then (1:ℝ) else 0) := by
        intro t ht hi h1
        have hl := hordLen t; rw [h1] at hl
        rcases hxs : orderedProposal (qAt t) with _ | ⟨a, _ | ⟨b, rest⟩⟩
        all_goals rw [hxs] at hl; simp at hl
        have := (hordMem' t i).2 hi; rw [hxs] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        subst this
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        have hs : selAt ω t = some i := by rw [hselAt, hselF, hxs]
        have : Mi ω t ↔ Av ω t := by rw [hMi']; simp [ht, hs]
        simp only [this]
      have hHalf : ∀ t, t < n → i ∈ proposalAt Q t →
          (1/2) * ∑ ω, (if Av ω t then (1:ℝ) else 0) ≤ ∑ ω, (if Mi ω t then (1:ℝ) else 0) := by
        intro t ht hi
        have hpos : 0 < (proposalAt Q t).card := Finset.card_pos.2 ⟨i, hi⟩
        have := hcardle t
        rcases (show (proposalAt Q t).card = 1 ∨ (proposalAt Q t).card = 2 by omega) with h | h
        · rw [hSingle t ht hi h]; linarith [hAvNN t]
        · have := hLB t ht hi h 0 (hT1nn t ht); linarith
      have hdivle : ∀ x y : ℝ, x ≤ y → x / Fintype.card (Fin n → OCRCoins) ≤ y / Fintype.card (Fin n → OCRCoins) :=
        fun x y h => div_le_div_of_nonneg_right h hN.le
      have hjn : j < n := hj
      unfold gammaOCRLowerBound
      simp only
      rw [ge_iff_le]
      by_cases h1 : i ∉ proposalAt Q j
      · rw [if_pos h1, hDM]; exact div_nonneg (hMNN j) hN.le
      rw [if_neg h1]
      by_cases h2 : (proposalAt Q j).card = 1
      · rw [if_pos h2, hDM, hAP, hSingle j hjn (not_not.1 h1) h2]
      rw [if_neg h2]
      have hi : i ∈ proposalAt Q j := not_not.1 h1
      have h2' : (proposalAt Q j).card = 2 := by
        have hpos : 0 < (proposalAt Q j).card := Finset.card_pos.2 ⟨i, hi⟩
        have := hcardle j; omega
      have hhalf : availableProbability d Q i j / 2 ≤ deltaMu d Q i j := by
        rw [hDM, hAP]
        have := hdivle _ _ (hHalf j hjn hi)
        rw [mul_div_assoc] at this
        linarith
      rcases hp : previousOccurrence Q i j with _ | j'
      · simp only [hp]; exact hhalf
      simp only [hp]
      split_ifs with h3
      · exact hhalf
      obtain ⟨hj'j, hij', -⟩ := hprevSome i j j' hp
      have hj'n : j' < n := by omega
      have hpos : 0 < (proposalAt Q j').card := Finset.card_pos.2 ⟨i, hij'⟩
      have := hcardle j'
      rcases (show (proposalAt Q j').card = 1 ∨ (proposalAt Q j').card = 2 by omega) with h4 | h4
      · rw [hAP j', hDM j', hSingle j' hj'n hij' h4]; simp only [sub_self, mul_zero, add_zero]; exact hhalf
      · have hl := hordLen j'; rw [h4] at hl
        rcases hxs : orderedProposal (qAt j') with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
        all_goals rw [hxs] at hl; simp at hl
        have k1 := hT1 j j' a b hjn hp (by omega) hxs
        have k2 := hLB j hjn hi h2' _ k1
        have k3 := hHalf j' hj'n hij'
        have key : (1/2) * ∑ ω, (if Av ω j then (1:ℝ) else 0) + (1/32) * (∑ ω, (if Av ω j' then (1:ℝ) else 0) -
            ∑ ω, (if Mi ω j' then (1:ℝ) else 0)) ≤ ∑ ω, (if Mi ω j then (1:ℝ) else 0) := by linarith
        have := hdivle _ _ key
        rw [hAP, hAP, hDM, hDM]
        have e : ((1/2) * ∑ ω, (if Av ω j then (1:ℝ) else 0) + (1/32) * (∑ ω, (if Av ω j' then (1:ℝ) else 0) -
            ∑ ω, (if Mi ω j' then (1:ℝ) else 0))) / Fintype.card (Fin n → OCRCoins) =
            (∑ ω, (if Av ω j then (1:ℝ) else 0)) / Fintype.card (Fin n → OCRCoins) / 2 +
            1 / 32 * ((∑ ω, (if Av ω j' then (1:ℝ) else 0)) / Fintype.card (Fin n → OCRCoins) -
            (∑ ω, (if Mi ω j' then (1:ℝ) else 0)) / Fintype.card (Fin n → OCRCoins)) := by ring
        rw [e] at this
        exact this
