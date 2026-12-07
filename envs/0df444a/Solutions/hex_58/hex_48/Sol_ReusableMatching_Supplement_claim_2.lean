-- Prove2me | solution 1 for ReusableMatching.Supplement.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:05:22.816666+00:00
-- url     : https://prove2.me/submissions/a52a5b05-56e8-4295-a840-a92786f0a975

import Mathlib
import Definitions.hex_c5.hex_4f.Def_ReusableMatching_Supplement_OCRRun

open ReusableMatching
open ReusableMatching.Supplement

set_option autoImplicit false

/-- **Claim 2** of Delong, Farhadi, Niazadeh, Sivan & Udwani, *Online Bipartite Matching with
Reusable Resources*, arXiv:2110.07084v2, p.18 (proof pp.30–33).

For every sequence of one- or two-vertex proposals and every offline vertex, Algorithm 2 matches
that vertex equally often in expectation when the proposal sequence is processed forward and
backward.

**Formalization Note.** Rounds and the rental window are zero-based, `d ≥ 1`, and expectations are
finite averages over the three independent fair bits per round.  The fixed order on `V` labels the
two elements of each set; Algorithm 2 is symmetric in those labels. -/
theorem solution {V : Type*} [Fintype V] [LinearOrder V]
    (d : ℕ) (hd : 1 ≤ d) (Q : List (Proposal V)) (hQ : IsOCRSequence Q) (i : V) :
    mu d Q i = mu d Q.reverse i := by
      obtain ⟨xsL, hxsL⟩ : ∃ f : List (Proposal V) → ℕ → List V,
          ∀ Q k, f Q k = (proposalAt Q k).sort (· ≤ ·) := ⟨_, fun _ _ => rfl⟩
      obtain ⟨bv, hbv⟩ : ∃ f : V → V → Bool → V, ∀ a b β, f a b β = if β then b else a :=
        ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨Tst, hTst⟩ : ∃ T : List (Proposal V) → (ℕ → OCRCoins) → ℕ → V → ℕ → OCRStatus,
        ∀ Q c k v t, T Q c k v t =
        match previousOccurrence Q v k with
        | none => .unknown
        | some p =>
          match xsL Q p with
          | a :: b :: _ =>
            if t < p + d ∧ (c p).sender = true ∧ bv a b (c p).second = v then
              (if (c p).second = (c p).first then .selected else .notSelected) else .unknown
          | _ => .unknown := ⟨_, fun _ _ _ _ _ => rfl⟩
      obtain ⟨sel, hsel⟩ : ∃ S : List (Proposal V) → (ℕ → OCRCoins) → ℕ → Option V,
        ∀ Q c k, S Q c k =
        match xsL Q k with
        | [] => none
        | [a] => some a
        | a :: b :: _ =>
          if (c k).sender then some (bv a b (c k).first) else
            match Tst Q c k (bv a b (c k).second) k with
            | .selected => some (bv a b !(c k).second)
            | .notSelected => some (bv a b (c k).second)
            | .unknown => some (bv a b (c k).first) := ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨tape, htape⟩ : ∃ tp : (Q : List (Proposal V)) → (Fin Q.length → OCRCoins) → ℕ → OCRCoins,
        ∀ Q ω t, tp Q ω t = if h : t < Q.length then ω ⟨t, h⟩ else default := ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨Fcoin, hFcoin⟩ : ∃ F : List (Proposal V) → (ℕ → OCRCoins) → ℕ → Bool,
        ∀ Q c r, F Q c r =
        match xsL Q (Q.length - 1 - r) with
        | a :: b :: _ =>
          if (c (Q.length - 1 - r)).sender then
            match previousOccurrence Q.reverse (bv a b (c (Q.length - 1 - r)).second) r with
            | some r'' =>
              match xsL Q (Q.length - 1 - r'') with
              | a'' :: b'' :: _ =>
                if Q.length - 1 - r'' < (Q.length - 1 - r) + d ∧ (c (Q.length - 1 - r'')).sender = false ∧
                    bv a'' b'' (c (Q.length - 1 - r'')).second = bv a b (c (Q.length - 1 - r)).second
                  then (c (Q.length - 1 - r'')).first else (c (Q.length - 1 - r)).first
              | _ => (c (Q.length - 1 - r)).first
            | none => (c (Q.length - 1 - r)).first
          else
            match Tst Q c (Q.length - 1 - r) (bv a b (c (Q.length - 1 - r)).second) (Q.length - 1 - r) with
            | .selected => !(c (Q.length - 1 - r)).second
            | .notSelected => (c (Q.length - 1 - r)).second
            | .unknown => (c (Q.length - 1 - r)).first
        | _ => (c (Q.length - 1 - r)).first := ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨Gc, hGc⟩ : ∃ G : List (Proposal V) → (ℕ → OCRCoins) → ℕ → OCRCoins,
        ∀ Q c r, G Q c r =
        ⟨!(c (Q.length - 1 - r)).sender, Fcoin Q c r, (c (Q.length - 1 - r)).second⟩ :=
        ⟨_, fun _ _ _ => rfl⟩
      obtain ⟨sigmaMap, hsig⟩ : ∃ sg : (Q : List (Proposal V)) → (Fin Q.length → OCRCoins) →
          Fin Q.reverse.length → OCRCoins, ∀ Q ω r, sg Q ω r = Gc Q (tape Q ω) r.val :=
        ⟨_, fun _ _ _ => rfl⟩
      have run_char : ∀ (Q : List (Proposal V)) (ω : Fin Q.length → OCRCoins),
            (OCRRun d Q ω).matchedAt.length = Q.length ∧ ∀ t < Q.length, ∀ v : V,
              ((OCRRun d Q ω).matchedAt[t]? = some (some v) ↔
                (sel Q (tape Q ω) t = some v ∧ ∀ t' < t, (OCRRun d Q ω).matchedAt[t']? = some (some v) → t' + d ≤ t)) := by
        intro Q ω
        classical
        have happ : ∀ (l1 : List (Proposal V)) (c1 : List OCRCoins) (s : OCRState V) (q : Proposal V) (co : OCRCoins),
            l1.length = c1.length →
            ocrRunList d s (l1 ++ [q]) (c1 ++ [co]) = ocrStep d (ocrRunList d s l1 c1) q co := by
          intro l1
          induction l1 with
          | nil =>
            intro c1 s q co h
            cases c1 with
            | nil => rfl
            | cons _ _ => simp at h
          | cons x xs ih =>
            intro c1 s q co h
            cases c1 with
            | nil => simp at h
            | cons y ys =>
              simp only [List.cons_append, ocrRunList]
              exact ih ys _ q co (by simpa using h)
        set c := tape Q ω with hc
        have hpa : ∀ k (hk : k < Q.length), proposalAt Q k = Q[k].vertices := by
          intro k hk; simp [proposalAt, List.getElem?_eq_getElem hk]
        have hxs : ∀ k (hk : k < Q.length), xsL Q k = orderedProposal Q[k] := by
          intro k hk; rw [hxsL, hpa k hk]; rfl
        have hprev_succ : ∀ v k, previousOccurrence Q v (k+1) =
            if v ∈ proposalAt Q k then some k else previousOccurrence Q v k := by
          intro v k
          by_cases hv : v ∈ proposalAt Q k
          · simp only [previousOccurrence, hv, if_true, Finset.range_add_one, Finset.filter_insert]
            rw [dif_pos (Finset.insert_nonempty _ _)]
            congr 1
            apply le_antisymm
            · apply Finset.max'_le
              intro y hy
              rcases Finset.mem_insert.1 hy with h | h
              · omega
              · have := Finset.mem_range.1 (Finset.mem_filter.1 h).1; omega
            · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
          · simp only [previousOccurrence, hv, if_false, Finset.range_add_one, Finset.filter_insert]
        have hprev_lt : ∀ v k p, previousOccurrence Q v k = some p → p < k := by
          intro v k p h
          simp only [previousOccurrence] at h
          split_ifs at h with hne
          · cases h
            have := Finset.max'_mem _ hne
            exact Finset.mem_range.1 (Finset.mem_filter.1 this).1
        have hTU : ∀ v k t, k + d ≤ t → Tst Q c k v t = .unknown := by
          intro v k t hkt
          rw [hTst]
          rcases hp : previousOccurrence Q v k with _ | p
          · rfl
          · have := hprev_lt v k p hp
            simp only
            split
            · rw [if_neg]; omega
            · rfl
        have hTsame : ∀ v k t, v ∉ proposalAt Q k → Tst Q c (k+1) v t = Tst Q c k v t := by
          intro v k t hv
          rw [hTst, hTst, hprev_succ, if_neg hv]
        have hbit : ∀ (a b : V) β, bitVertex [a, b] β = some (bv a b β) := by
          intro a b β; cases β <;> simp [bitVertex, hbv]

        have hlen : ∀ k (hk : k < Q.length), (orderedProposal Q[k]).length ≤ 2 := by
          intro k hk; unfold orderedProposal; rw [Finset.length_sort]; exact Q[k].card_le_two
        have hmem : ∀ k (hk : k < Q.length) v, v ∈ proposalAt Q k ↔ v ∈ orderedProposal Q[k] := by
          intro k hk v; rw [hpa k hk]; unfold orderedProposal; rw [Finset.mem_sort]
        have hnd : ∀ k (hk : k < Q.length), (orderedProposal Q[k]).Nodup := by
          intro k hk; unfold orderedProposal; exact Finset.sort_nodup _ _
        have stepT : ∀ k (hk : k < Q.length) (s : OCRState V), s.round = k →
            (∀ v t, k ≤ t → s.tau v t = Tst Q c k v t) →
            ∃ tau', (∀ v t, k + 1 ≤ t → tau' v t = Tst Q c (k+1) v t) ∧
              ocrStep d s Q[k] (c k) = advanceOCR d s tau' (sel Q c k) := by
          intro k hk s hr hinv
          have hsel' := hsel Q c k
          rw [hxs k hk] at hsel'
          have hT' : ∀ v t, v ∈ proposalAt Q k → Tst Q c (k+1) v t =
              match orderedProposal Q[k] with
              | a :: b :: _ =>
                if t < k + d ∧ (c k).sender = true ∧ bv a b (c k).second = v then
                  (if (c k).second = (c k).first then .selected else .notSelected) else .unknown
              | _ => .unknown := by
            intro v t hv
            rw [hTst, hprev_succ, if_pos hv]
            simp only
            rw [hxs k hk]
          have hl := hlen k hk
          have hm := hmem k hk
          have hn := hnd k hk
          rcases hx : orderedProposal Q[k] with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
          · rw [hx] at hsel'
            refine ⟨s.tau, ?_, ?_⟩
            · intro v t ht
              have hv : v ∉ proposalAt Q k := by rw [hm, hx]; simp
              rw [hTsame v k t hv]; exact hinv v t (by omega)
            · simp only [ocrStep, hx, hsel']
          · rw [hx] at hsel'
            refine ⟨setTauInterval s.tau a s.round d .unknown, ?_, ?_⟩
            · intro v t ht
              by_cases hv : v ∈ proposalAt Q k
              · rw [hT' v t hv, hx]
                have hva : v = a := by rw [hm, hx] at hv; simpa using hv
                subst hva
                simp only [setTauInterval, hr, true_and]
                split_ifs with h1
                · rfl
                · rw [hinv _ t (by omega)]; exact hTU _ _ _ (by omega)
              · rw [hTsame v k t hv]
                have hva : v ≠ a := by rw [hm, hx] at hv; simpa using hv
                simp only [setTauInterval, hva, false_and, if_false]
                exact hinv v t (by omega)
            · simp only [ocrStep, hx, hsel']
          · rw [hx] at hsel'
            have hab : a ≠ b := by rw [hx] at hn; simpa using hn
            have hvab : ∀ v, v ∈ proposalAt Q k ↔ v = a ∨ v = b := by intro v; rw [hm, hx]; simp
            have hba : b ≠ a := fun h => hab h.symm
            rcases hck : c k with ⟨sd, f, m⟩
            rw [hck] at hsel'
            cases sd
            · -- receiver
              refine ⟨setTauInterval (setTauInterval s.tau a s.round d .unknown) b s.round d .unknown, ?_, ?_⟩
              · intro v t ht
                by_cases hv : v ∈ proposalAt Q k
                · rw [hT' v t hv, hx, hck]
                  rcases (hvab v).1 hv with rfl | rfl
                  · simp only [setTauInterval, hr, hab, hba, false_and, if_false, true_and, Bool.false_eq_true, and_false]
                    split_ifs
                    · rfl
                    · rw [hinv _ t (by omega)]; exact hTU _ _ _ (by omega)
                  · simp only [setTauInterval, hr, hab, hba, false_and, if_false, true_and, Bool.false_eq_true, and_false]
                    split_ifs <;> first | rfl | (rw [hinv _ t (by omega)]; exact hTU _ _ _ (by omega)) | omega
                · rw [hTsame v k t hv]
                  have h1 : v ≠ a := fun h => hv ((hvab v).2 (Or.inl h))
                  have h2 : v ≠ b := fun h => hv ((hvab v).2 (Or.inr h))
                  simp only [setTauInterval, h1, h2, false_and, if_false]
                  exact hinv v t (by omega)
              · rw [hsel']
                simp only [ocrStep, hx, hck, hbit, Bool.false_eq_true, if_false, hr]
                rw [hinv _ k le_rfl]
                cases Tst Q c k (bv a b m) k <;> rfl
            · -- sender
              refine ⟨setTauInterval (setTauInterval s.tau (bv a b !m) s.round d .unknown) (bv a b m) s.round d
                (if m = f then .selected else .notSelected), ?_, ?_⟩
              · intro v t ht
                by_cases hv : v ∈ proposalAt Q k
                · rw [hT' v t hv, hx, hck]
                  rcases (hvab v).1 hv with rfl | rfl <;> cases m <;> cases f <;>
                    simp only [setTauInterval, hr, hab, hba, hbv, false_and, if_false, true_and, and_true,
                      Bool.false_eq_true, and_false, if_true, Bool.not_false, Bool.not_true] <;>
                    split_ifs <;> first | rfl | (rw [hinv _ t (by omega)]; exact hTU _ _ _ (by omega)) | omega
                · rw [hTsame v k t hv]
                  have h1 : v ≠ a := fun h => hv ((hvab v).2 (Or.inl h))
                  have h2 : v ≠ b := fun h => hv ((hvab v).2 (Or.inr h))
                  have h3 : ∀ β, v ≠ bv a b β := by intro β; cases β <;> simp [hbv, h1, h2]
                  simp only [setTauInterval, h3, false_and, if_false]
                  exact hinv v t (by omega)
              · rw [hsel']
                simp only [ocrStep, hx, hck, hbit, if_true, hr]
          · rw [hx] at hl; simp at hl
        have hadv : ∀ (s : OCRState V) tau' (sv : Option V), advanceOCR d s tau' sv =
            { round := s.round + 1, tau := tau',
              matchedAt := s.matchedAt ++ [match sv with
                | some i => if ocrAvailable d s i then some i else none
                | none => none] } := by
          intro s tau' sv; rfl
        have hcsk : ∀ k (hk : k < (List.ofFn ω).length), (List.ofFn ω)[k] = c k := by
          intro k hk
          have hk' : k < Q.length := by simpa using hk
          simp [hc, htape, hk']
        have hinvk : ∀ k ≤ Q.length,
            let s := ocrRunList d (initialOCRState V) (Q.take k) ((List.ofFn ω).take k)
            s.round = k ∧ s.matchedAt.length = k ∧
            (∀ t < k, ∀ v, (s.matchedAt[t]? = some (some v) ↔
              sel Q c t = some v ∧ ∀ t' < t, s.matchedAt[t']? = some (some v) → t' + d ≤ t)) ∧
            (∀ v t, k ≤ t → s.tau v t = Tst Q c k v t) := by
          intro k
          induction k with
          | zero =>
            intro _
            simp only [List.take_zero]
            refine ⟨rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
            intro v t _
            rw [hTst]
            have : previousOccurrence Q v 0 = none := by
              simp [previousOccurrence]
            rw [this]; rfl
          | succ k ih =>
            intro hk1
            have hk : k < Q.length := by omega
            obtain ⟨hr, hl, hmt, htau⟩ := ih (by omega)
            have hk2 : k < (List.ofFn ω).length := by simpa using hk
            rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2]
            simp only [Option.toList_some]
            rw [happ _ _ _ _ _ (by simp), hcsk k hk2]
            set s := ocrRunList d (initialOCRState V) (Q.take k) ((List.ofFn ω).take k) with hs
            obtain ⟨tau', ht1, ht2⟩ := stepT k hk s hr htau
            rw [ht2, hadv]
            simp only
            refine ⟨by rw [hr], by simp [hl], ?_, ht1⟩
            have hold : ∀ t < k, ∀ x, (s.matchedAt ++ [x])[t]? = s.matchedAt[t]? := by
              intro t ht x; rw [List.getElem?_append_left (by omega)]
            intro t ht v
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
            · rw [hold t ht, hmt t ht v]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun t' ht' h => h2 t' ht' (by rwa [hold t' (by omega)] at h)⟩
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun t' ht' h => h2 t' ht' (by rwa [hold t' (by omega)])⟩
            · rw [List.getElem?_append_right (by omega)]
              simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
              have hold' : ∀ t' < t, (s.matchedAt ++ [match sel Q c t with
                  | some i => if ocrAvailable d s i then some i else none
                  | none => none])[t']? = s.matchedAt[t']? := fun t' ht' => hold t' ht' _
              constructor
              · intro h
                rcases hsv : sel Q c t with _ | w
                · rw [hsv] at h; simp at h
                · rw [hsv] at h
                  simp only at h
                  split_ifs at h with hav
                  · cases h
                    refine ⟨rfl, fun t' ht' h' => ?_⟩
                    rw [hold t' ht'] at h'
                    have := hav t' (by omega) h'; omega
              · rintro ⟨h1, h2⟩
                rw [h1]
                simp only
                rw [if_pos]
                intro t' ht' h'
                rw [hr]; exact h2 t' (by omega) (by rw [hold t' (by omega)]; exact h')
        obtain ⟨_, hl, hmt, _⟩ := hinvk Q.length le_rfl
        simp only [List.take_length, List.take_of_length_le (le_of_eq (List.length_ofFn (f := ω)))] at hl hmt
        exact ⟨hl, hmt⟩
      have count_eq : ∀ (d n : ℕ) (i : V) (m m' : List (Option V)) (A A' : ℕ → Prop)
          (hm : m.length = n) (hm' : m'.length = n) (hA : ∀ r < n, (A' r ↔ A (n-1-r)))
          (hc : ∀ t < n, (m[t]? = some (some i) ↔ A t ∧ ∀ t' < t, m[t']? = some (some i) → t'+d ≤ t))
          (hc' : ∀ t < n, (m'[t]? = some (some i) ↔ A' t ∧ ∀ t' < t, m'[t']? = some (some i) → t'+d ≤ t)),
          m.count (some i) = m'.count (some i) := by
        intro d n i m m' A A' hm hm' hA hc hc'
        classical
        have hcnt : ∀ l : List (Option V), l.count (some i) =
            ((Finset.range l.length).filter (fun t => l[t]? = some (some i))).card := by
          intro l
          induction l using List.reverseRecOn with
          | nil => simp
          | append_singleton l x ih =>
            rw [List.count_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
              Finset.filter_insert]
            have hfc : (Finset.range l.length).filter (fun t => (l ++ [x])[t]? = some (some i)) =
                (Finset.range l.length).filter (fun t => l[t]? = some (some i)) := by
              apply Finset.filter_congr
              intro t ht
              rw [Finset.mem_range] at ht
              rw [List.getElem?_append_left ht]
            rw [hfc]
            have hl : (l ++ [x])[l.length]? = some x := by simp
            rw [hl]
            by_cases hx : x = some i
            · subst hx
              rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]
              simp
            · rw [if_neg (by simpa using hx)]
              simp [hx]
        have core : ∀ (M B : Finset ℕ), (∀ t ∈ B, t ∉ M → ∃ x ∈ M, x < t ∧ t < x + d) →
            (∀ x ∈ B, ∀ y ∈ B, x < y → x + d ≤ y) → B.card ≤ M.card := by
          intro M B hdom hsep
          let f : ℕ → ℕ := fun b => if h : b ∈ M then b else
            (if h' : ∃ x ∈ M, x < b ∧ b < x + d then Classical.choose h' else 0)
          have hf : ∀ b ∈ B, b ∉ M → f b ∈ M ∧ f b < b ∧ b < f b + d := by
            intro b hb hbM
            have h' := hdom b hb hbM
            simp only [f, dif_neg hbM, dif_pos h']
            exact Classical.choose_spec h'
          have hfM : ∀ b ∈ B, b ∈ M → f b = b := by
            intro b _ hbM
            simp only [f, dif_pos hbM]
          apply Finset.card_le_card_of_injOn f
          · intro b hb
            by_cases hbM : b ∈ M
            · rw [hfM b hb hbM]; exact hbM
            · exact (hf b hb hbM).1
          · have key : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 < b2 → f b1 = f b2 → False := by
              intro b1 h1 b2 h2 hlt heq
              have hs := hsep b1 h1 b2 h2 hlt
              by_cases m1 : b1 ∈ M <;> by_cases m2 : b2 ∈ M
              · rw [hfM b1 h1 m1, hfM b2 h2 m2] at heq; omega
              · have := hf b2 h2 m2; rw [hfM b1 h1 m1] at heq; omega
              · have := hf b1 h1 m1; rw [hfM b2 h2 m2] at heq; omega
              · have := hf b1 h1 m1; have := hf b2 h2 m2; omega
            intro b1 h1 b2 h2 heq
            rcases lt_trichotomy b1 b2 with h | h | h
            · exact (key b1 h1 b2 h2 h heq).elim
            · exact h
            · exact (key b2 h2 b1 h1 h heq.symm).elim
        have half : ∀ (m m' : List (Option V)) (A A' : ℕ → Prop),
            m.length = n → m'.length = n → (∀ r < n, A' r → A (n-1-r)) →
            (∀ t < n, (m[t]? = some (some i) ↔ A t ∧ ∀ t' < t, m[t']? = some (some i) → t'+d ≤ t)) →
            (∀ t < n, (m'[t]? = some (some i) ↔ A' t ∧ ∀ t' < t, m'[t']? = some (some i) → t'+d ≤ t)) →
            m'.count (some i) ≤ m.count (some i) := by
          intro m m' A A' hm hm' hA hc hc'
          rw [hcnt, hcnt, hm, hm']
          set M := (Finset.range n).filter (fun t => m[t]? = some (some i))
          set M' := (Finset.range n).filter (fun t => m'[t]? = some (some i))
          have hinj : Set.InjOn (fun r => n - 1 - r) (M' : Set ℕ) := by
            intro a ha b hb hab
            simp only [M', Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
            simp only at hab
            omega
          rw [← Finset.card_image_of_injOn hinj]
          apply core
          · intro t ht htM
            rw [Finset.mem_image] at ht
            obtain ⟨r, hr, rfl⟩ := ht
            simp only [M', Finset.mem_filter, Finset.mem_range] at hr
            have hAr := ((hc' r hr.1).1 hr.2).1
            have hAt := hA r hr.1 hAr
            have htn : n - 1 - r < n := by omega
            have hnot : ¬ (m[n-1-r]? = some (some i)) := by
              intro h; exact htM (by simp [M, Finset.mem_filter, htn, h])
            rw [hc _ htn] at hnot
            push_neg at hnot
            obtain ⟨t', ht', hm1, hlt⟩ := hnot hAt
            refine ⟨t', ?_, ht', by omega⟩
            simp only [M, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hm1⟩
          · intro x hx y hy hxy
            rw [Finset.mem_image] at hx hy
            obtain ⟨r1, hr1, rfl⟩ := hx
            obtain ⟨r2, hr2, rfl⟩ := hy
            simp only [M', Finset.mem_filter, Finset.mem_range] at hr1 hr2
            have h21 : r2 < r1 := by omega
            have := ((hc' r1 hr1.1).1 hr1.2).2 r2 h21 hr2.2
            omega
        apply le_antisymm
        · apply half m' m A' A hm' hm _ hc' hc
          intro r hr h
          have := (hA (n-1-r) (by omega)).2
          have e : n - 1 - (n - 1 - r) = r := by omega
          rw [e] at this
          exact this h
        · exact half m m' A A' hm hm' (fun r hr h => (hA r hr).1 h) hc hc'
      have sel_sigma : ∀ (Q : List (Proposal V)) (ω : Fin Q.length → OCRCoins) (r : ℕ), r < Q.length →
          sel Q.reverse (tape Q.reverse (sigmaMap Q ω)) r = sel Q (tape Q ω) (Q.length - 1 - r) := by
        intro Q ω r hr
        have hPrev : ∀ (Q : List (Proposal V)) (v : V) (k p : ℕ), previousOccurrence Q v k = some p ↔
            (p < k ∧ v ∈ proposalAt Q p ∧ ∀ u, p < u → u < k → v ∉ proposalAt Q u) := by
          intro Q v k p
          unfold previousOccurrence
          dsimp only
          split_ifs with h
          · simp only [Option.some.injEq]
            constructor
            · rintro rfl
              have hm := Finset.max'_mem _ h
              simp only [Finset.mem_filter, Finset.mem_range] at hm
              refine ⟨hm.1, hm.2, fun u hu1 hu2 hu3 => ?_⟩
              have : u ≤ ((Finset.range k).filter (fun t => v ∈ proposalAt Q t)).max' h := Finset.le_max' _ u (by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hu2, hu3⟩)
              omega
            · rintro ⟨h1, h2, h3⟩
              apply le_antisymm
              · apply Finset.max'_le
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_range] at hy
                by_contra hc
                exact h3 y (by omega) hy.1 hy.2
              · exact Finset.le_max' _ p (by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨h1, h2⟩)
          · simp only [false_iff]
            rintro ⟨h1, h2, -⟩
            exact h ⟨p, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨h1, h2⟩⟩
        have hPA : ∀ r, r < Q.length → proposalAt Q.reverse r = proposalAt Q (Q.length - 1 - r) := by
          intro r hr
          unfold proposalAt
          rw [List.getElem?_reverse hr]
        have hX : ∀ r, r < Q.length → xsL Q.reverse r = xsL Q (Q.length - 1 - r) := by
          intro r hr
          rw [hxsL, hxsL, hPA r hr]
        have hTape : ∀ r, r < Q.length → tape Q.reverse (sigmaMap Q ω) r = Gc Q (tape Q ω) r := by
          intro r hr
          rw [htape, dif_pos (by simpa using hr), hsig]
        have hRev : ∀ (v : V) (r r'' : ℕ), r < Q.length → v ∈ proposalAt Q (Q.length - 1 - r) →
            previousOccurrence Q.reverse v r = some r'' →
            r'' < r ∧ previousOccurrence Q v (Q.length - 1 - r'') = some (Q.length - 1 - r) := by
          intro v r r'' hr hv h
          rw [hPrev] at h
          rw [hPrev]
          obtain ⟨h1, h2, h3⟩ := h
          refine ⟨h1, by omega, hv, fun u hu1 hu2 hu3 => ?_⟩
          have := h3 (Q.length - 1 - u) (by omega) (by omega)
          rw [hPA _ (by omega)] at this
          exact this (by rwa [show Q.length - 1 - (Q.length - 1 - u) = u by omega])
        set c := tape Q ω with hcdef
        set c' := tape Q.reverse (sigmaMap Q ω) with hc'def
        have hc'r : ∀ r, r < Q.length → c' r = ⟨!(c (Q.length-1-r)).sender, Fcoin Q c r, (c (Q.length-1-r)).second⟩ :=
          fun r hr => by rw [hTape r hr, hGc]
        rw [hsel, hsel, hX r hr, hc'r r hr]
        rcases hxs : xsL Q (Q.length - 1 - r) with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rfl
        · rfl
        · cases hs : (c (Q.length - 1 - r)).sender
          · simp only [Bool.not_false, if_true, if_false]
            rw [hFcoin Q c r, hxs]
            simp only [hs]
            cases Tst Q c (Q.length - 1 - r) (bv a b (c (Q.length - 1 - r)).second) (Q.length - 1 - r) <;> rfl
          · simp only [Bool.not_true, hs, if_true, Bool.false_eq_true, if_false]
            have hvmem : ∀ β, bv a b β ∈ proposalAt Q (Q.length - 1 - r) := by
              intro β
              have h1 : bv a b β ∈ xsL Q (Q.length - 1 - r) := by
                rw [hxs, hbv]; cases β <;> simp
              rw [hxsL, Finset.mem_sort] at h1
              exact h1
            rw [hTst Q.reverse c' r]
            rcases hp : previousOccurrence Q.reverse (bv a b (c (Q.length - 1 - r)).second) r with _ | r''
            · simp only
              rw [hFcoin Q c r, hxs]
              simp only [hs, hp, if_true]
            · obtain ⟨hr''r, hpf⟩ := hRev _ r r'' hr (hvmem _) hp
              simp only
              rw [hX r'' (by omega), hc'r r'' (by omega)]
              rcases hxs'' : xsL Q (Q.length - 1 - r'') with _ | ⟨a'', _ | ⟨b'', rest''⟩⟩
              · simp only
                rw [hFcoin Q c r, hxs]
                simp only [hs, hp, hxs'', if_true]
              · simp only
                rw [hFcoin Q c r, hxs]
                simp only [hs, hp, hxs'', if_true]
              · simp only
                rw [hFcoin Q c r, hxs]
                simp only [hs, hp, hxs'', if_true]
                by_cases hC : Q.length - 1 - r'' < Q.length - 1 - r + d ∧
                    (c (Q.length - 1 - r'')).sender = false ∧
                    bv a'' b'' (c (Q.length - 1 - r'')).second = bv a b (c (Q.length - 1 - r)).second
                · have hC' : r < r'' + d ∧ (!(c (Q.length - 1 - r'')).sender) = true ∧
                      bv a'' b'' (c (Q.length - 1 - r'')).second = bv a b (c (Q.length - 1 - r)).second :=
                    ⟨by omega, by simp [hC.2.1], hC.2.2⟩
                  rw [if_pos hC', if_pos hC]
                  have hF : Fcoin Q c r'' = (if (c (Q.length - 1 - r)).second = (c (Q.length - 1 - r)).first
                      then !(c (Q.length - 1 - r'')).second else (c (Q.length - 1 - r'')).second) := by
                    rw [hFcoin Q c r'', hxs'']
                    simp only [hC.2.1, Bool.false_eq_true, if_false]
                    rw [hC.2.2, hTst Q c, hpf]
                    simp only
                    rw [hxs]
                    simp only
                    rw [if_pos (by simp only [hs, and_true]; omega)]
                    split_ifs <;> rfl
                  rw [hF]
                  cases (c (Q.length - 1 - r)).second <;> cases (c (Q.length - 1 - r)).first <;>
                    cases (c (Q.length - 1 - r'')).second <;> simp
                · rw [if_neg (by intro h; apply hC; exact ⟨by omega, by simpa using h.2.1, h.2.2⟩), if_neg hC]
      have sigma_inj : ∀ (Q : List (Proposal V)), Function.Injective (sigmaMap Q) := by
        intro Q ω1 ω2 h
        -- P1: characterization of previousOccurrence
        have P1 : ∀ (Q : List (Proposal V)) (v : V) (k p : ℕ), previousOccurrence Q v k = some p ↔
            (p < k ∧ v ∈ proposalAt Q p ∧ ∀ u, p < u → u < k → v ∉ proposalAt Q u) := by
          intro Q v k p
          unfold previousOccurrence
          simp only
          split_ifs with hne
          · simp only [Option.some.injEq]
            constructor
            · rintro rfl
              have hm := Finset.max'_mem _ hne
              simp only [Finset.mem_filter, Finset.mem_range] at hm
              refine ⟨hm.1, hm.2, fun u hu hu2 hv => ?_⟩
              have hu : u ∈ (Finset.range k).filter (fun t => v ∈ proposalAt Q t) :=
                Finset.mem_filter.2 ⟨Finset.mem_range.2 hu2, hv⟩
              have : u ≤ _ := Finset.le_max' _ u hu
              omega
            · rintro ⟨h1, h2, h3⟩
              have hm := Finset.max'_mem _ hne
              simp only [Finset.mem_filter, Finset.mem_range] at hm
              have hp' : p ∈ (Finset.range k).filter (fun t => v ∈ proposalAt Q t) :=
                Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
              have hle : p ≤ _ := Finset.le_max' _ p hp'
              by_contra hneq
              exact h3 _ (lt_of_le_of_ne hle (Ne.symm hneq)) hm.1 hm.2
          · simp only [false_iff]
            rintro ⟨h1, h2, -⟩
            exact hne ⟨p, by simp [h1, h2]⟩
        have P2 : ∀ r < Q.length, proposalAt Q.reverse r = proposalAt Q (Q.length - 1 - r) := by
          intro r hr
          unfold proposalAt
          rw [List.getElem?_reverse hr]
        have memx : ∀ k (a b : V) rest (β : Bool), xsL Q k = a :: b :: rest →
            bv a b β ∈ proposalAt Q k := by
          intro k a b rest β hx
          have : bv a b β ∈ xsL Q k := by
            rw [hx, hbv]; cases β <;> simp
          rw [hxsL] at this
          exact (Finset.mem_sort _).1 this
        -- P3: reverse previous occurrence gives forward previous occurrence
        have P3 : ∀ (v : V) t r'', t < Q.length → v ∈ proposalAt Q t →
            previousOccurrence Q.reverse v (Q.length - 1 - t) = some r'' →
            r'' < Q.length - 1 - t ∧ previousOccurrence Q v (Q.length - 1 - r'') = some t := by
          intro v t r'' ht hv hp
          rw [P1] at hp
          obtain ⟨h1, h2, h3⟩ := hp
          refine ⟨h1, ?_⟩
          rw [P1]
          refine ⟨by omega, hv, fun u hu hu2 hvu => ?_⟩
          apply h3 (Q.length - 1 - u) (by omega) (by omega)
          rw [P2 _ (by omega)]
          have e : Q.length - 1 - (Q.length - 1 - u) = u := by omega
          rw [e]; exact hvu
        have P4 : ∀ (v : V) t p, t < Q.length → v ∈ proposalAt Q t →
            previousOccurrence Q v t = some p →
            previousOccurrence Q.reverse v (Q.length - 1 - p) = some (Q.length - 1 - t) := by
          intro v t p ht hv hp
          rw [P1] at hp
          obtain ⟨h1, h2, h3⟩ := hp
          rw [P1]
          refine ⟨by omega, ?_, fun u hu hu2 hvu => ?_⟩
          · rw [P2 _ (by omega)]
            have e : Q.length - 1 - (Q.length - 1 - t) = t := by omega
            rw [e]; exact hv
          · rw [P2 _ (by omega)] at hvu
            exact h3 (Q.length - 1 - u) (by omega) (by omega) hvu
        have hG : ∀ r < Q.length, Gc Q (tape Q ω1) r = Gc Q (tape Q ω2) r := by
          intro r hr
          have := congrFun h ⟨r, by simpa using hr⟩
          rwa [hsig, hsig] at this
        obtain ⟨c1, hc1⟩ : ∃ c, c = tape Q ω1 := ⟨_, rfl⟩
        obtain ⟨c2, hc2⟩ : ∃ c, c = tape Q ω2 := ⟨_, rfl⟩
        rw [← hc1, ← hc2] at hG
        have hGt : ∀ t < Q.length, (c1 t).sender = (c2 t).sender ∧
            Fcoin Q c1 (Q.length - 1 - t) = Fcoin Q c2 (Q.length - 1 - t) ∧
            (c1 t).second = (c2 t).second := by
          intro t ht
          have := hG (Q.length - 1 - t) (by omega)
          rw [hGc, hGc] at this
          have e : Q.length - 1 - (Q.length - 1 - t) = t := by omega
          rw [e] at this
          simp only [OCRCoins.mk.injEq, Bool.not_inj_iff] at this
          exact this
        have hout : ∀ t, ¬ t < Q.length → c1 t = c2 t := by
          intro t ht
          rw [hc1, hc2, htape, htape, dif_neg ht, dif_neg ht]
        have hS : ∀ t, (c1 t).sender = (c2 t).sender := by
          intro t; by_cases ht : t < Q.length
          · exact (hGt t ht).1
          · rw [hout t ht]
        have hM : ∀ t, (c1 t).second = (c2 t).second := by
          intro t; by_cases ht : t < Q.length
          · exact (hGt t ht).2.2
          · rw [hout t ht]
        have hFirst : ∀ t < Q.length, (c1 t).first = (c2 t).first := by
          intro t ht
          have hFt := (hGt t ht).2.1
          rw [hFcoin, hFcoin] at hFt
          have e : Q.length - 1 - (Q.length - 1 - t) = t := by omega
          rw [e] at hFt
          rcases hx : xsL Q t with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simpa only [hx] using hFt
          · simpa only [hx] using hFt
          simp only [hx, hS, hM] at hFt
          rcases h2s : (c2 t).sender
          · -- forward receiver
            simp only [h2s, Bool.false_eq_true, ↓reduceIte] at hFt
            rw [hTst, hTst] at hFt
            rcases hp : previousOccurrence Q (bv a b (c2 t).second) t with _ | p
            · simpa only [hp] using hFt
            simp only [hp] at hFt
            rcases hxp : xsL Q p with _ | ⟨a', _ | ⟨b', rest'⟩⟩
            · simpa only [hxp] using hFt
            · simpa only [hxp] using hFt
            simp only [hxp, hS, hM] at hFt
            by_cases hC : t < p + d ∧ (c2 p).sender = true ∧ bv a' b' (c2 p).second = bv a b (c2 t).second
            swap
            · rw [if_neg hC, if_neg hC] at hFt; simpa using hFt
            -- linked from p
            have hpt : p < t := ((P1 _ _ _ _).1 hp).1
            have hv : bv a b (c2 t).second ∈ proposalAt Q t := memx t a b rest _ hx
            have h4 := P4 _ t p ht hv hp
            have hF' := (hGt p (by omega)).2.1
            rw [hFcoin, hFcoin] at hF'
            have e' : Q.length - 1 - (Q.length - 1 - p) = p := by omega
            rw [e'] at hF'
            simp only [hxp, hS, hM, hC.2.1, ↓reduceIte, hC.2.2, h4, e, hx] at hF'
            simp only [hC.1, h2s, and_true, true_and, ↓reduceIte] at hF'
            exact hF'
          · -- forward sender
            simp only [h2s, ↓reduceIte] at hFt
            rcases hp : previousOccurrence Q.reverse (bv a b (c2 t).second) (Q.length - 1 - t) with _ | r''
            · simpa only [hp] using hFt
            simp only [hp] at hFt
            rcases hx'' : xsL Q (Q.length - 1 - r'') with _ | ⟨a'', _ | ⟨b'', rest''⟩⟩
            · simpa only [hx''] using hFt
            · simpa only [hx''] using hFt
            simp only [hx''] at hFt
            by_cases hC : Q.length - 1 - r'' < t + d ∧ (c2 (Q.length - 1 - r'')).sender = false ∧
                bv a'' b'' (c2 (Q.length - 1 - r'')).second = bv a b (c2 t).second
            swap
            · rw [if_neg hC, if_neg hC] at hFt; exact hFt
            have hv : bv a b (c2 t).second ∈ proposalAt Q t := memx t a b rest _ hx
            obtain ⟨hr'', h3⟩ := P3 _ t r'' ht hv hp
            have hF2 := (hGt (Q.length - 1 - r'') (by omega)).2.1
            rw [hFcoin, hFcoin] at hF2
            have e'' : Q.length - 1 - (Q.length - 1 - (Q.length - 1 - r'')) = Q.length - 1 - r'' := by omega
            rw [e''] at hF2
            simp only [hx'', hS, hM, hC.2.1, Bool.false_eq_true, ↓reduceIte, hC.2.2] at hF2
            rw [hTst, hTst] at hF2
            simp only [h3, hx, hS, hM] at hF2
            simp only [hC.1, h2s, and_true, true_and, ↓reduceIte] at hF2
            revert hF2
            generalize (c1 t).first = x
            generalize (c2 t).first = y
            generalize (c2 t).second = z
            generalize (c2 (Q.length - 1 - r'')).second = w
            cases x <;> cases y <;> cases z <;> cases w <;> simp
        funext ⟨t, ht⟩
        have e1 := hS t
        have e2 := hM t
        have e3 := hFirst t ht
        rw [hc1, hc2, htape, htape, dif_pos ht, dif_pos ht] at e1 e2 e3
        revert e1 e2 e3
        cases ω1 ⟨t, ht⟩
        cases ω2 ⟨t, ht⟩
        intro e1 e2 e3
        simp only at e1 e2 e3
        rw [e1, e2, e3]
      have hcnt : ∀ ω, ((OCRRun d Q ω).matchedAt.count (some i) : ℝ) =
          ((OCRRun d Q.reverse (sigmaMap Q ω)).matchedAt.count (some i) : ℝ) := by
        intro ω
        congr 1
        obtain ⟨h1, h2⟩ := run_char Q ω
        obtain ⟨h1', h2'⟩ := run_char Q.reverse (sigmaMap Q ω)
        exact count_eq d Q.length i _ _ (fun t => sel Q (tape Q ω) t = some i)
          (fun r => sel Q.reverse (tape Q.reverse (sigmaMap Q ω)) r = some i) h1
          (by simpa using h1') (fun r hr => by simp only [sel_sigma Q ω r hr])
          (fun t ht => h2 t ht i) (fun t ht => h2' t (by simpa using ht) i)
      have hbij : Function.Bijective (sigmaMap Q) := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨sigma_inj Q, by simp⟩
      unfold mu finiteExpectation
      rw [Fintype.sum_bijective _ hbij _ (fun ω' => ((OCRRun d Q.reverse ω').matchedAt.count (some i) : ℝ)) hcnt]
      congr 1
      simp
