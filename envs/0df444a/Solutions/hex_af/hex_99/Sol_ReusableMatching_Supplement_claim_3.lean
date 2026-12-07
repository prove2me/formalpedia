-- Prove2me | solution 1 for ReusableMatching.Supplement.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:05:40.19609+00:00
-- url     : https://prove2.me/submissions/e418b0e8-c602-4e29-9263-cd30118284ef

import Mathlib
import Definitions.hex_c5.hex_4f.Def_ReusableMatching_Supplement_OCRRun

open ReusableMatching
open ReusableMatching.Supplement

set_option autoImplicit false

/-- **Claim 3** of Delong et al., arXiv:2110.07084v2, p.22 (proof p.34).

For every proposal sequence whose first round is randomized, conditioning that first round to be
a receiver can only lower the expected number of matches of a fixed vertex, while conditioning it
to be a sender can only raise that expectation.

**Formalization Note.** The paper applies this to a backward sequence; quantifying over every list
whose first proposal has two vertices is the same domain, because every such list may be regarded
as a backward sequence.  Conditional expectations are finite uniform averages, and the hypothesis
on the first proposal makes both conditioning events nonempty. -/
theorem solution {V : Type*} [Fintype V] [LinearOrder V]
    (d : ℕ) (hd : 1 ≤ d) (Q : List (Proposal V)) (hQ : IsOCRSequence Q) (i : V)
    (hfirst : (proposalAt Q 0).card = 2) :
    muReceiver d Q i ≤ mu d Q i ∧ mu d Q i ≤ muSender d Q i := by
      have key : ∀ (q0 : Proposal V) (qs : List (Proposal V)), (proposalAt (q0 :: qs) 0).card = 2 → ∀ s : Bool,
          ∑ f : Bool, (∑ ω : Fin qs.length → OCRCoins, ((ocrRunList d (ocrStep d (initialOCRState V) q0 ⟨false, f, s⟩) qs (List.ofFn ω)).matchedAt.count (some i) : ℝ))
          ≤ ∑ f : Bool, (∑ ω : Fin qs.length → OCRCoins, ((ocrRunList d (ocrStep d (initialOCRState V) q0 ⟨true, f, s⟩) qs (List.ofFn ω)).matchedAt.count (some i) : ℝ)) := by
          classical
          have stepRecv : ∀ (s : OCRState V) (q : Proposal V) (a b : V) (f sc : Bool), orderedProposal q = [a, b] →
              ocrStep d s q ⟨false, f, sc⟩ = advanceOCR d s
                (setTauInterval (setTauInterval s.tau a s.round d .unknown) b s.round d .unknown)
                (match s.tau (if sc then b else a) s.round with
                  | .selected => some (if sc then a else b)
                  | .notSelected => some (if sc then b else a)
                  | .unknown => some (if f then b else a)) := by
            intro s q a b f sc hxs
            unfold ocrStep
            simp only [hxs]
            cases f <;> cases sc <;> simp [bitVertex] <;> split <;> simp_all
          have stepSend : ∀ (s : OCRState V) (q : Proposal V) (a b : V) (f sc : Bool), orderedProposal q = [a, b] →
              ocrStep d s q ⟨true, f, sc⟩ = advanceOCR d s
                (setTauInterval (setTauInterval s.tau (if sc then a else b) s.round d .unknown)
                  (if sc then b else a) s.round d (if sc = f then .selected else .notSelected))
                (some (if f then b else a)) := by
            intro s q a b f sc hxs
            unfold ocrStep
            simp only [hxs]
            cases f <;> cases sc <;> simp [bitVertex]
          have stepOne : ∀ (s : OCRState V) (q : Proposal V) (a : V) (c : OCRCoins), orderedProposal q = [a] →
              ocrStep d s q c = advanceOCR d s (setTauInterval s.tau a s.round d .unknown) (some a) := by
            intro s q a c hxs
            unfold ocrStep
            simp only [hxs]
          have NF : ∀ (q : Proposal V) (c : OCRCoins), ∃ (T : (V → ℕ → OCRStatus) → ℕ → V → ℕ → OCRStatus)
              (Ch : (V → OCRStatus) → Option V),
              (∀ s : OCRState V, ocrStep d s q c = advanceOCR d s (T s.tau s.round) (Ch (fun v => s.tau v s.round))) ∧
              (∀ t1 t2 n v r, (T t1 n v r = t1 v r ∧ T t2 n v r = t2 v r) ∨
                  (v ∈ q.vertices ∧ n < r ∧ T t1 n v r = T t2 n v r)) ∧
              (∀ t1 t2 n, ∀ v ∈ q.vertices, ∀ r, n < r → r < n + d → T t1 n v r = T t2 n v r) ∧
              (∀ g1 g2 : V → OCRStatus, (∀ v, (orderedProposal q).length = 2 → c.sender = false →
                  bitVertex (orderedProposal q) c.second = some v → g1 v = g2 v) → Ch g1 = Ch g2) := by
            intro q c
            have hmem : ∀ v, v ∈ orderedProposal q ↔ v ∈ q.vertices := by
              intro v; simp [orderedProposal]
            have hlen : (orderedProposal q).length ≤ 2 := by
              simp [orderedProposal, q.card_le_two]
            rcases hxs : orderedProposal q with _ | ⟨a, _ | ⟨b, _ | ⟨e, l⟩⟩⟩
            · refine ⟨fun t _ => t, fun _ => none, ?_, ?_, ?_, ?_⟩
              · intro s; unfold ocrStep; simp only [hxs]
              · intro t1 t2 n v r; left; exact ⟨rfl, rfl⟩
              · intro t1 t2 n v hv; have := (hmem v).2 hv; rw [hxs] at this; simp at this
              · intro g1 g2 _; rfl
            · have ha : a ∈ q.vertices := (hmem a).1 (by rw [hxs]; simp)
              refine ⟨fun t n => setTauInterval t a n d .unknown, fun _ => some a, ?_, ?_, ?_, ?_⟩
              · intro s; exact stepOne s q a c hxs
              · intro t1 t2 n v r
                by_cases h : v = a ∧ n < r ∧ r < n + d
                · right; obtain ⟨rfl, h1, h2⟩ := h; simp [setTauInterval, h1, h2, ha]
                · left; simp only [setTauInterval, if_neg h]; exact ⟨trivial, trivial⟩
              · intro t1 t2 n v hv r h1 h2
                have : v ∈ orderedProposal q := (hmem v).2 hv
                rw [hxs] at this; simp at this; subst this
                simp [setTauInterval, h1, h2]
              · intro g1 g2 _; rfl
            · have ha : a ∈ q.vertices := (hmem a).1 (by rw [hxs]; simp)
              have hb : b ∈ q.vertices := (hmem b).1 (by rw [hxs]; simp)
              have hlen2 : (orderedProposal q).length = 2 := by rw [hxs]; rfl
              have hvab : ∀ v ∈ q.vertices, v = a ∨ v = b := by
                intro v hv; have : v ∈ orderedProposal q := (hmem v).2 hv
                rw [hxs] at this; simpa using this
              obtain ⟨sd, f, sc⟩ := c
              cases sd
              · refine ⟨fun t n => setTauInterval (setTauInterval t a n d .unknown) b n d .unknown,
                  fun g => match g (if sc then b else a) with
                    | .selected => some (if sc then a else b)
                    | .notSelected => some (if sc then b else a)
                    | .unknown => some (if f then b else a), ?_, ?_, ?_, ?_⟩
                · intro s; exact stepRecv s q a b f sc hxs
                · intro t1 t2 n v r
                  by_cases h : (v = a ∨ v = b) ∧ n < r ∧ r < n + d
                  · right; obtain ⟨hv, h1, h2⟩ := h
                    rcases hv with rfl | rfl <;> simp [setTauInterval, h1, h2, ha, hb]
                  · left; simp only [setTauInterval]
                    have h' : ¬ (v = a ∧ n < r ∧ r < n + d) := fun h'' => h ⟨Or.inl h''.1, h''.2⟩
                    have h'' : ¬ (v = b ∧ n < r ∧ r < n + d) := fun h'' => h ⟨Or.inr h''.1, h''.2⟩
                    rw [if_neg h'', if_neg h', if_neg h'', if_neg h']; exact ⟨rfl, rfl⟩
                · intro t1 t2 n v hv r h1 h2
                  rcases hvab v hv with rfl | rfl <;> simp [setTauInterval, h1, h2]
                · intro g1 g2 hg
                  have := hg (if sc then b else a) rfl rfl (by cases sc <;> simp [bitVertex])
                  simp only [this]
              · refine ⟨fun t n => setTauInterval (setTauInterval t (if sc then a else b) n d .unknown)
                  (if sc then b else a) n d (if sc = f then .selected else .notSelected),
                  fun _ => some (if f then b else a), ?_, ?_, ?_, ?_⟩
                · intro s; exact stepSend s q a b f sc hxs
                · intro t1 t2 n v r
                  by_cases h : (v = a ∨ v = b) ∧ n < r ∧ r < n + d
                  · right; obtain ⟨hv, h1, h2⟩ := h
                    rcases hv with rfl | rfl <;> cases sc <;> simp [setTauInterval, h1, h2, ha, hb]
                  · left; simp only [setTauInterval]
                    have h' : ¬ (v = a ∧ n < r ∧ r < n + d) := fun h'' => h ⟨Or.inl h''.1, h''.2⟩
                    have h'' : ¬ (v = b ∧ n < r ∧ r < n + d) := fun h'' => h ⟨Or.inr h''.1, h''.2⟩
                    cases sc <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
                      rw [if_neg h'', if_neg h', if_neg h'', if_neg h'] <;> exact ⟨rfl, rfl⟩
                · intro t1 t2 n v hv r h1 h2
                  rcases hvab v hv with rfl | rfl <;> cases sc <;> simp [setTauInterval, h1, h2]
                · intro g1 g2 _; rfl
            · exfalso; rw [hxs] at hlen; simp at hlen
          have advM : ∀ (s : OCRState V) t ch, ∃ e, (advanceOCR d s t ch).matchedAt = s.matchedAt ++ [e] ∧
              ∀ v, (e = some v ↔ ch = some v ∧ ocrAvailable d s v) := by
            intro s t ch
            cases ch with
            | none => exact ⟨none, by simp [advanceOCR]⟩
            | some w =>
              by_cases h : ocrAvailable d s w
              · refine ⟨some w, by simp [advanceOCR, h], ?_⟩
                intro v; constructor
                · intro hv; cases hv; exact ⟨rfl, h⟩
                · rintro ⟨hv, _⟩; exact hv
              · refine ⟨none, by simp [advanceOCR, h], ?_⟩
                intro v; constructor
                · intro hv; cases hv
                · rintro ⟨hv, h'⟩; cases hv; exact absurd h' h
          have gapp : ∀ (l : List (Option V)) (e : Option V) (t : ℕ), (l ++ [e])[t]? =
              if t < l.length then l[t]? else if t = l.length then some e else none := by
            intro l e t
            split_ifs with h1 h2
            · exact List.getElem?_append_left h1
            · subst h2; simp
            · rw [List.getElem?_eq_none]; simp; omega
          -- availability after appending
          have availApp : ∀ (s : OCRState V) (e : Option V) (r : ℕ), s.matchedAt.length = s.round →
              ((∀ t < s.round + 1, (s.matchedAt ++ [e])[t]? = some (some i) → t + d ≤ r) ↔
                ((∀ t < s.round, s.matchedAt[t]? = some (some i) → t + d ≤ r) ∧ (e = some i → s.round + d ≤ r))) := by
            intro s e r hl
            constructor
            · intro h
              refine ⟨fun t ht hm => h t (by omega) (by rw [gapp, if_pos (by omega)]; exact hm), fun he => ?_⟩
              exact h s.round (by omega) (by rw [gapp, if_neg (by omega), if_pos hl.symm, he])
            · rintro ⟨h1, h2⟩ t ht hm
              rw [gapp] at hm
              split_ifs at hm with h3 h4
              · exact h1 t (by omega) hm
              · have : e = some i := by simpa using hm
                have := h2 this; omega
          have availBig : ∀ (s : OCRState V) (r : ℕ), s.matchedAt.length = s.round → s.round + d ≤ r + 1 →
              ∀ t < s.round, s.matchedAt[t]? = some (some i) → t + d ≤ r := by
            intro s r _ h t ht _; omega
          have cntApp : ∀ (l : List (Option V)) (e : Option V), ((l ++ [e]).count (some i) : ℕ) =
              l.count (some i) + (if e = some i then 1 else 0) := by
            intro l e
            rw [List.count_append]
            by_cases h : e = some i
            · subst h; simp
            · simp [h]
          let avl : OCRState V → ℕ → Prop := fun s r =>
            ∀ t < s.round, s.matchedAt[t]? = some (some i) → t + d ≤ r
          let EqH : OCRState V → OCRState V → Prop := fun G L => G.round = L.round ∧
            G.matchedAt.length = G.round ∧ L.matchedAt.length = L.round ∧
            G.matchedAt.count (some i) = L.matchedAt.count (some i) ∧
            ∀ t : ℕ, (G.matchedAt[t]? = some (some i) ↔ L.matchedAt[t]? = some (some i))
          let Inv : OCRState V → OCRState V → Prop := fun G L => G.round = L.round ∧
            G.matchedAt.length = G.round ∧ L.matchedAt.length = L.round ∧
            (∀ v r, G.round ≤ r → G.tau v r = L.tau v r) ∧
            ((G.matchedAt.count (some i) = L.matchedAt.count (some i) + 1 ∧
                ∀ r, G.round ≤ r → avl G r → avl L r) ∨
              (G.matchedAt.count (some i) = L.matchedAt.count (some i) ∧
                ∀ r, G.round ≤ r → avl L r → avl G r))
          have lenAdv : ∀ (s : OCRState V) t ch, s.matchedAt.length = s.round →
              (advanceOCR d s t ch).matchedAt.length = (advanceOCR d s t ch).round := by
            intro s t ch hl
            obtain ⟨e, hm, _⟩ := advM s t ch
            rw [hm]; simp [hl]; rfl
          have cntAdv : ∀ (s : OCRState V) t ch, (advanceOCR d s t ch).matchedAt.count (some i) =
              s.matchedAt.count (some i) + (if (ch = some i ∧ ocrAvailable d s i) then 1 else 0) := by
            intro s t ch
            obtain ⟨e, hm, he⟩ := advM s t ch
            rw [hm, cntApp]
            by_cases h : e = some i
            · rw [if_pos h, if_pos ((he i).1 h)]
            · rw [if_neg h, if_neg (fun h' => h ((he i).2 h'))]
          have availAdv : ∀ (s : OCRState V) t ch r, s.matchedAt.length = s.round →
              (avl (advanceOCR d s t ch) r ↔
                (avl s r ∧ ((ch = some i ∧ ocrAvailable d s i) → s.round + d ≤ r))) := by
            intro s t ch r hl
            obtain ⟨e, hm, he⟩ := advM s t ch
            show (∀ t' < s.round + 1, (advanceOCR d s t ch).matchedAt[t']? = some (some i) → t' + d ≤ r) ↔ _
            rw [hm, availApp s e r hl, he i]
          have histAdv : ∀ (s : OCRState V) t ch t', s.matchedAt.length = s.round →
              ((advanceOCR d s t ch).matchedAt[t']? = some (some i) ↔
                ((t' < s.round ∧ s.matchedAt[t']? = some (some i)) ∨
                  (t' = s.round ∧ ch = some i ∧ ocrAvailable d s i))) := by
            intro s t ch t' hl
            obtain ⟨e, hm, he⟩ := advM s t ch
            rw [hm, gapp, hl]
            split_ifs with h1 h2
            · constructor
              · intro h; exact Or.inl ⟨h1, h⟩
              · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; omega
            · constructor
              · intro h; right; refine ⟨h2, (he i).1 (by simpa using h)⟩
              · rintro (⟨h, _⟩ | ⟨_, h⟩); omega; simpa using (he i).2 h
            · constructor
              · intro h; cases h
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
          have advEH : ∀ (G L : OCRState V) tG tL chG chL, EqH G L →
              ((chG = some i ∧ ocrAvailable d G i) ↔ (chL = some i ∧ ocrAvailable d L i)) →
              EqH (advanceOCR d G tG chG) (advanceOCR d L tL chL) := by
            intro G L tG tL chG chL h he
            obtain ⟨hr, hlG, hlL, hc, hh⟩ := h
            refine ⟨show G.round + 1 = L.round + 1 by rw [hr], lenAdv G tG chG hlG, lenAdv L tL chL hlL, ?_, ?_⟩
            · rw [cntAdv, cntAdv, hc]
              by_cases h1 : chL = some i ∧ ocrAvailable d L i
              · rw [if_pos h1, if_pos (he.2 h1)]
              · rw [if_neg h1, if_neg (fun h2 => h1 (he.1 h2))]
            · intro t
              rw [histAdv G tG chG t hlG, histAdv L tL chL t hlL, hh t, he, hr]
          have EH2Inv : ∀ G L, EqH G L → (∀ v r, G.round ≤ r → G.tau v r = L.tau v r) → Inv G L := by
            intro G L h ht
            obtain ⟨hr, hlG, hlL, hc, hh⟩ := h
            exact ⟨hr, hlG, hlL, ht, Or.inr ⟨hc, fun r _ hL t ht hm => hL t (hr ▸ ht) ((hh t).1 hm)⟩⟩
          have advB2 : ∀ (G L : OCRState V) tG tL chG chL, EqH G L →
              (chL = some i → ocrAvailable d L i → chG = some i) →
              (∀ v r, G.round + 1 ≤ r → tG v r = tL v r) →
              Inv (advanceOCR d G tG chG) (advanceOCR d L tL chL) := by
            intro G L tG tL chG chL h hch ht
            have havail : ocrAvailable d G i ↔ ocrAvailable d L i := by
              obtain ⟨hr, _, _, _, hh⟩ := h
              unfold ocrAvailable; rw [hr]; simp only [hh]
            have ht' : ∀ v r, (advanceOCR d G tG chG).round ≤ r →
                (advanceOCR d G tG chG).tau v r = (advanceOCR d L tL chL).tau v r := fun v r h => ht v r h
            by_cases hL : chL = some i ∧ ocrAvailable d L i
            · exact EH2Inv _ _ (advEH G L tG tL chG chL h
                ⟨fun _ => hL, fun _ => ⟨hch hL.1 hL.2, havail.2 hL.2⟩⟩) ht'
            by_cases hG : chG = some i ∧ ocrAvailable d G i
            · obtain ⟨hr, hlG, hlL, hc, hh⟩ := h
              refine ⟨show G.round + 1 = L.round + 1 by rw [hr], lenAdv G tG chG hlG, lenAdv L tL chL hlL,
                ht', Or.inl ⟨?_, ?_⟩⟩
              · rw [cntAdv, cntAdv, hc, if_pos hG, if_neg hL]
              · intro r hr' hA
                rw [availAdv _ _ _ _ hlG] at hA
                rw [availAdv _ _ _ _ hlL]
                refine ⟨fun t ht2 hm => hA.1 t (hr ▸ ht2) ((hh t).2 hm), fun h' => absurd h' hL⟩
            · exact EH2Inv _ _ (advEH G L tG tL chG chL h
                ⟨fun h' => absurd h' hG, fun h' => absurd h' hL⟩) ht'
          have advB1 : ∀ (G L : OCRState V) tG tL ch, Inv G L →
              (∀ v r, G.round + 1 ≤ r → tG v r = tL v r) →
              Inv (advanceOCR d G tG ch) (advanceOCR d L tL ch) := by
            intro G L tG tL ch h ht
            obtain ⟨hr, hlG, hlL, htau, hcase⟩ := h
            refine ⟨show G.round + 1 = L.round + 1 by rw [hr], lenAdv G tG ch hlG, lenAdv L tL ch hlL,
              fun v r h => ht v r h, ?_⟩
            rw [cntAdv, cntAdv]
            have hR : ∀ r, (advanceOCR d G tG ch).round ≤ r ↔ G.round + 1 ≤ r := fun r => Iff.rfl
            simp only [hR, availAdv _ _ _ _ hlG, availAdv _ _ _ _ hlL]
            have big : ∀ (s : OCRState V) r, s.matchedAt.length = s.round → s.round + d ≤ r + 1 → avl s r :=
              fun s r hl h => availBig s r hl h
            by_cases hch : ch = some i
            · by_cases haG : ocrAvailable d G i <;> by_cases haL : ocrAvailable d L i <;>
                simp only [hch, haG, haL, true_and, and_true, and_false, if_true, if_false, false_and,
                  IsEmpty.forall_iff, forall_true_left, true_implies, false_implies, not_true_eq_false] <;>
                rcases hcase with ⟨hc, hA⟩ | ⟨hc, hB⟩
              · left; refine ⟨by omega, fun r h1 h2 => ⟨hA r (by omega) h2.1, by omega⟩⟩
              · right; refine ⟨by omega, fun r h1 h2 => ⟨hB r (by omega) h2.1, by omega⟩⟩
              · exfalso; apply haL; intro t ht hm; have := hA G.round le_rfl haG t ht hm; omega
              · left; refine ⟨by omega, fun r h1 h2 => big L r hlL (by omega)⟩
              · right; refine ⟨by omega, fun r h1 h2 => big G r hlG (by omega)⟩
              · exfalso; apply haG; intro t ht hm; have := hB G.round le_rfl (by
                  intro t' ht' hm'; have := haL t' ht' hm'; omega) t ht hm; omega
              · left; exact ⟨by omega, fun r h1 h2 => hA r (by omega) h2⟩
              · right; exact ⟨by omega, fun r h1 h2 => hB r (by omega) h2⟩
            · simp only [hch, false_and, if_false, IsEmpty.forall_iff, and_true, add_zero, false_implies]
              rcases hcase with ⟨hc, hA⟩ | ⟨hc, hB⟩
              · left; exact ⟨hc, fun r h1 h2 => hA r (by omega) h2⟩
              · right; exact ⟨hc, fun r h1 h2 => hB r (by omega) h2⟩
          have stepInv : ∀ (G L : OCRState V) q c, Inv G L → Inv (ocrStep d G q c) (ocrStep d L q c) := by
            intro G L q c h
            obtain ⟨T, Ch, hNF, hP1, _, hP3⟩ := NF q c
            have hr := h.1
            have htau := h.2.2.2.1
            rw [hNF G, hNF L]
            have hch : Ch (fun v => L.tau v L.round) = Ch (fun v => G.tau v G.round) :=
              hP3 _ _ (fun v _ _ _ => by rw [← hr]; exact (htau v G.round le_rfl).symm)
            rw [hch, ← hr]
            apply advB1 G L _ _ _ h
            intro v r hr'
            rcases hP1 G.tau L.tau G.round v r with ⟨h1, h2⟩ | ⟨_, _, h3⟩
            · rw [h1, h2]; exact htau v r (by omega)
            · exact h3
          have runInv : ∀ (qs : List (Proposal V)) (G L : OCRState V) (cs : List OCRCoins), Inv G L →
              Inv (ocrRunList d G qs cs) (ocrRunList d L qs cs) := by
            intro qs
            induction qs with
            | nil => intro G L cs h; cases cs <;> exact h
            | cons q qs ih =>
              intro G L cs h
              cases cs with
              | nil => exact h
              | cons c cs => exact ih _ _ cs (stepInv G L q c h)
          let W : OCRState V → List (Proposal V) → ℝ := fun s qs => ∑ ω : Fin qs.length → OCRCoins,
            ((ocrRunList d s qs (List.ofFn ω)).matchedAt.count (some i) : ℝ)
          have Wmono : ∀ qs G L, Inv G L → W L qs ≤ W G qs := by
            intro qs G L h
            apply Finset.sum_le_sum
            intro ω _
            have h2 := runInv qs G L (List.ofFn ω) h
            have : (ocrRunList d L qs (List.ofFn ω)).matchedAt.count (some i) ≤
                (ocrRunList d G qs (List.ofFn ω)).matchedAt.count (some i) := by
              rcases h2.2.2.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega
            exact_mod_cast this
          have Wcons : ∀ s q qs, W s (q :: qs) = ∑ c, W (ocrStep d s q c) qs := by
            intro s q qs
            show ∑ ω : Fin (qs.length + 1) → OCRCoins, _ = _
            rw [← (Fin.consEquiv (fun _ => OCRCoins)).sum_comp, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro ω _
            simp [Fin.consEquiv, List.ofFn_succ, ocrRunList]
          have EHavail : ∀ G L, EqH G L → (ocrAvailable d G i ↔ ocrAvailable d L i) := by
            intro G L h
            obtain ⟨hr, _, _, _, hh⟩ := h
            unfold ocrAvailable; rw [hr]; simp only [hh]
          have adv0 : ∀ (X : OCRState V) t ch, 1 ≤ X.round → X.matchedAt.length = X.round →
              (advanceOCR d X t ch).matchedAt[0]? = X.matchedAt[0]? := by
            intro X t ch h1 hl
            obtain ⟨e, hm, _⟩ := advM X t ch
            rw [hm, gapp, if_pos (by omega)]
          have W0 : ∀ s, W s [] = (s.matchedAt.count (some i) : ℝ) := by
            intro s; simp [W, ocrRunList]
          have pairW : ∀ qs (G L : OCRState V) tG tL chG chL, EqH G L →
              (chL = some i → ocrAvailable d L i → chG = some i) →
              (∀ v r, G.round + 1 ≤ r → tG v r = tL v r) →
              W (advanceOCR d L tL chL) qs ≤ W (advanceOCR d G tG chG) qs :=
            fun qs G L tG tL chG chL h1 h2 h3 => Wmono qs _ _ (advB2 G L tG tL chG chL h1 h2 h3)
          have bitMem : ∀ (q : Proposal V) (b : Bool) (v : V), bitVertex (orderedProposal q) b = some v →
              v ∈ q.vertices := by
            intro q b v h
            have : v ∈ orderedProposal q := List.mem_of_getElem? h
            simpa [orderedProposal] using this
          have quad : ∀ (qs : List (Proposal V)) (Rx Rb Sx Sb : OCRState V) (x b : V),
              Rx.round = Sx.round → Rb.round = Sx.round → Sb.round = Sx.round → 1 ≤ Sx.round →
              EqH Sx Rx → EqH Sb Rb → (i ≠ x → i ≠ b → EqH Sx Rb ∧ EqH Sb Rx) →
              Rx.matchedAt[0]? = some (some x) → Rb.matchedAt[0]? = some (some b) →
              (∀ v r, Sx.round ≤ r → Rb.tau v r = Rx.tau v r) →
              (∀ v r, Sx.round ≤ r → (v ≠ x ∨ d ≤ r) → Sx.tau v r = Rx.tau v r ∧ Sb.tau v r = Rx.tau v r) →
              (∀ r, Sx.round ≤ r → r < d → Rx.tau x r = .unknown ∧ Sx.tau x r = .selected ∧
                Sb.tau x r = .notSelected) →
              W Rx qs + W Rb qs ≤ W Sx qs + W Sb qs := by
            intro qs
            induction qs with
            | nil =>
              intro Rx Rb Sx Sb x b _ _ _ _ hEx hEb _ _ _ _ _ _
              rw [W0, W0, W0, W0]
              have h1 : (Sx.matchedAt.count (some i) : ℝ) = Rx.matchedAt.count (some i) := by
                exact_mod_cast hEx.2.2.2.1
              have h2 : (Sb.matchedAt.count (some i) : ℝ) = Rb.matchedAt.count (some i) := by
                exact_mod_cast hEb.2.2.2.1
              linarith
            | cons q qs ih =>
              intro Rx Rb Sx Sb x b hr1 hr2 hr3 hr0 hEx hEb hcr hRx0 hRb0 hT1 hT2 hT3
              by_cases hdr : d ≤ Sx.round
              · have i1 : Inv Sx Rx := EH2Inv _ _ hEx (fun v r hr => (hT2 v r hr (Or.inr (by omega))).1)
                have i2 : Inv Sb Rb := EH2Inv _ _ hEb (fun v r hr => by
                  rw [(hT2 v r (hr3 ▸ hr) (Or.inr (by omega))).2, hT1 v r (hr3 ▸ hr)])
                linarith [Wmono (q :: qs) _ _ i1, Wmono (q :: qs) _ _ i2]
              rw [not_le] at hdr
              rw [Wcons, Wcons, Wcons, Wcons, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              set n := Sx.round with hn
              by_cases hxq : x ∈ q.vertices
              · have hnRx : ¬ ocrAvailable d Rx x := by
                  intro h; have := h 0 (by omega) hRx0; omega
                have hnRb : ¬ ocrAvailable d Rb b := by
                  intro h; have := h 0 (by omega) hRb0; omega
                have key4 : ∀ (yv : V) (TRx TRb TSx TSb : V → ℕ → OCRStatus), x ≠ yv →
                    (∀ v r, n + 1 ≤ r → TRb v r = TRx v r) → (∀ v r, n + 1 ≤ r → TSx v r = TRx v r) →
                    (∀ v r, n + 1 ≤ r → TSb v r = TRx v r) →
                    W (advanceOCR d Rx TRx (some x)) qs + W (advanceOCR d Rx TRx (some yv)) qs +
                      W (advanceOCR d Rb TRb (some x)) qs + W (advanceOCR d Rb TRb (some yv)) qs ≤
                    2 * W (advanceOCR d Sx TSx (some yv)) qs + 2 * W (advanceOCR d Sb TSb (some x)) qs := by
                  intro yv TRx TRb TSx TSb hxy t1 t2 t3
                  by_cases hcr0 : i ≠ x ∧ i ≠ b
                  · have hcr' := hcr hcr0.1 hcr0.2
                    have p1 := pairW qs Sb Rx TSb TRx (some x) (some x) hcr'.2 (fun h _ => h)
                      (fun v r hr => t3 v r (by omega))
                    have p2 := pairW qs Sx Rx TSx TRx (some yv) (some yv) hEx (fun h _ => h)
                      (fun v r hr => t2 v r (by omega))
                    have p3 := pairW qs Sb Rb TSb TRb (some x) (some x) hEb (fun h _ => h)
                      (fun v r hr => (t3 v r (by omega)).trans (t1 v r (by omega)).symm)
                    have p4 := pairW qs Sx Rb TSx TRb (some yv) (some yv) hcr'.1 (fun h _ => h)
                      (fun v r hr => (t2 v r (by omega)).trans (t1 v r (by omega)).symm)
                    linarith
                  · have hib : i = x ∨ i = b := by
                      by_contra hh; push Not at hh; exact hcr0 hh
                    have p1 := pairW qs Sx Rx TSx TRx (some yv) (some x) hEx
                      (fun h ha => by
                        have hxi : x = i := Option.some.inj h
                        rw [← hxi] at ha; exact absurd ha hnRx)
                      (fun v r hr => t2 v r (by omega))
                    have p2 := pairW qs Sx Rx TSx TRx (some yv) (some yv) hEx (fun h _ => h)
                      (fun v r hr => t2 v r (by omega))
                    have p3 := pairW qs Sb Rb TSb TRb (some x) (some x) hEb (fun h _ => h)
                      (fun v r hr => (t3 v r (by omega)).trans (t1 v r (by omega)).symm)
                    have p4 := pairW qs Sb Rb TSb TRb (some x) (some yv) hEb
                      (fun h ha => by
                        have hyi : yv = i := Option.some.inj h
                        rcases hib with hix | hib
                        · exact absurd (hyi.trans hix) (Ne.symm hxy)
                        · rw [hib] at ha; exact absurd ha hnRb)
                      (fun v r hr => (t3 v r (by omega)).trans (t1 v r (by omega)).symm)
                    linarith
                let flip : OCRCoins → OCRCoins := fun c => ⟨c.sender, !c.first, c.second⟩
                have hinv : Function.Involutive flip := by
                  intro c; cases c; simp [flip]
                let F : OCRCoins → ℝ := fun c => W (ocrStep d Rx q c) qs + W (ocrStep d Rb q c) qs
                let G : OCRCoins → ℝ := fun c => W (ocrStep d Sx q c) qs + W (ocrStep d Sb q c) qs
                have hsF : ∑ c, F (flip c) = ∑ c, F c := Equiv.sum_comp (hinv.toPerm flip) F
                have hsG : ∑ c, G (flip c) = ∑ c, G c := Equiv.sum_comp (hinv.toPerm flip) G
                have good : ∀ c, ¬ ((orderedProposal q).length = 2 ∧ c.sender = false ∧
                    bitVertex (orderedProposal q) c.second = some x) → F c ≤ G c := by
                  intro c hc
                  obtain ⟨T, Ch, hNF, hP1, hP2, hP3⟩ := NF q c
                  show W (ocrStep d Rx q c) qs + W (ocrStep d Rb q c) qs ≤
                    W (ocrStep d Sx q c) qs + W (ocrStep d Sb q c) qs
                  rw [hNF Rx, hNF Rb, hNF Sx, hNF Sb, hr1, hr2, hr3]
                  have hnx : ∀ v, (orderedProposal q).length = 2 → c.sender = false →
                      bitVertex (orderedProposal q) c.second = some v → v ≠ x := by
                    intro v hl hs hv hvx; subst hvx; exact hc ⟨hl, hs, hv⟩
                  have hchx : Ch (fun v => Sx.tau v n) = Ch (fun v => Rx.tau v n) :=
                    hP3 _ _ (fun v hl hs hv => (hT2 v n le_rfl (Or.inl (hnx v hl hs hv))).1)
                  have hchb : Ch (fun v => Sb.tau v n) = Ch (fun v => Rb.tau v n) :=
                    hP3 _ _ (fun v hl hs hv => by
                      rw [(hT2 v n le_rfl (Or.inl (hnx v hl hs hv))).2, hT1 v n le_rfl])
                  rw [hchx, hchb]
                  have htx : ∀ (X : OCRState V), (∀ v r, n ≤ r → (v ≠ x ∨ d ≤ r) → X.tau v r = Rx.tau v r) →
                      ∀ v r, n + 1 ≤ r → T X.tau n v r = T Rx.tau n v r := by
                    intro X hX v r hr
                    rcases hP1 X.tau Rx.tau n v r with ⟨h1, h2⟩ | ⟨_, _, h3⟩
                    · by_cases hv : v = x
                      · subst hv
                        by_cases hrd : d ≤ r
                        · rw [h1, h2]; exact hX _ r (by omega) (Or.inr hrd)
                        · exact hP2 X.tau Rx.tau n v hxq r (by omega) (by omega)
                      · rw [h1, h2]; exact hX v r (by omega) (Or.inl hv)
                    · exact h3
                  have tSx := htx Sx (fun v r hr hv => (hT2 v r hr hv).1)
                  have tSb := htx Sb (fun v r hr hv => (hT2 v r hr hv).2)
                  have tRb := htx Rb (fun v r hr _ => hT1 v r hr)
                  have e1 := pairW qs Sx Rx _ _ (Ch (fun v => Rx.tau v n)) _ hEx (fun h _ => h) tSx
                  have e2 := pairW qs Sb Rb _ _ (Ch (fun v => Rb.tau v n)) _ hEb (fun h _ => h)
                    (fun v r hr => (tSb v r (by omega)).trans (tRb v r (by omega)).symm)
                  linarith
                have bad : ∀ c, ((orderedProposal q).length = 2 ∧ c.sender = false ∧
                    bitVertex (orderedProposal q) c.second = some x) → F c + F (flip c) ≤ G c + G (flip c) := by
                  rintro ⟨sd, f, sc⟩ ⟨hl, hs, hbx⟩
                  simp only at hs hbx; subst hs
                  obtain ⟨a1, a2, hxs⟩ : ∃ a1 a2, orderedProposal q = [a1, a2] := by
                    rcases h : orderedProposal q with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, l⟩⟩⟩ <;> rw [h] at hl <;>
                      simp at hl
                    exact ⟨a1, a2, rfl⟩
                  have hne : a1 ≠ a2 := by
                    have hnd : (orderedProposal q).Nodup := Finset.sort_nodup _ _
                    rw [hxs] at hnd; simpa using hnd
                  rw [hxs] at hbx
                  have hx : x = if sc then a2 else a1 := by
                    cases sc <;> simp [bitVertex] at hbx <;> exact hbx.symm
                  show W (ocrStep d Rx q ⟨false, f, sc⟩) qs + W (ocrStep d Rb q ⟨false, f, sc⟩) qs +
                      (W (ocrStep d Rx q ⟨false, !f, sc⟩) qs + W (ocrStep d Rb q ⟨false, !f, sc⟩) qs) ≤
                    W (ocrStep d Sx q ⟨false, f, sc⟩) qs + W (ocrStep d Sb q ⟨false, f, sc⟩) qs +
                      (W (ocrStep d Sx q ⟨false, !f, sc⟩) qs + W (ocrStep d Sb q ⟨false, !f, sc⟩) qs)
                  simp only [stepRecv _ q a1 a2 _ sc hxs, hr1, hr2, hr3]
                  obtain ⟨u1, u2, u3⟩ := hT3 n le_rfl hdr
                  rw [← hx, u2, u3, hT1 x n le_rfl, u1]
                  have htq : ∀ (X : OCRState V), (∀ v r, n ≤ r → (v ≠ x ∨ d ≤ r) → X.tau v r = Rx.tau v r) →
                      ∀ v r, n + 1 ≤ r →
                        setTauInterval (setTauInterval X.tau a1 n d .unknown) a2 n d .unknown v r =
                        setTauInterval (setTauInterval Rx.tau a1 n d .unknown) a2 n d .unknown v r := by
                    intro X hX v r hr
                    simp only [setTauInterval]
                    by_cases h2 : v = a2 ∧ n < r ∧ r < n + d
                    · rw [if_pos h2, if_pos h2]
                    · rw [if_neg h2, if_neg h2]
                      by_cases h1 : v = a1 ∧ n < r ∧ r < n + d
                      · rw [if_pos h1, if_pos h1]
                      · rw [if_neg h1, if_neg h1]
                        by_cases hrd : d ≤ r
                        · exact hX v r (by omega) (Or.inr hrd)
                        · apply hX v r (by omega); left; intro hv; rw [hv, hx] at h1 h2
                          cases sc
                          · exact h1 ⟨rfl, by omega, by omega⟩
                          · exact h2 ⟨rfl, by omega, by omega⟩
                  have k := key4 (if sc then a1 else a2) _ _ _ _ (by rw [hx]; cases sc <;> simp [hne, Ne.symm hne])
                    (htq Rb (fun v r hr _ => hT1 v r hr)) (htq Sx (fun v r hr hv => (hT2 v r hr hv).1))
                    (htq Sb (fun v r hr hv => (hT2 v r hr hv).2))
                  rw [hx] at k ⊢
                  cases f <;> cases sc <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false,
                    Bool.false_eq_true] at k ⊢ <;> linarith
                have hall : ∀ c, F c + F (flip c) ≤ G c + G (flip c) := by
                  intro c
                  by_cases hc : (orderedProposal q).length = 2 ∧ c.sender = false ∧
                      bitVertex (orderedProposal q) c.second = some x
                  · exact bad c hc
                  · have hc' : ¬ ((orderedProposal q).length = 2 ∧ (flip c).sender = false ∧
                        bitVertex (orderedProposal q) (flip c).second = some x) := hc
                    linarith [good c hc, good (flip c) hc']
                have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hall c)
                have e1 : ∑ c, (F c + F (flip c)) = ∑ c, F c + ∑ c, F (flip c) := Finset.sum_add_distrib
                have e2 : ∑ c, (G c + G (flip c)) = ∑ c, G c + ∑ c, G (flip c) := Finset.sum_add_distrib
                show ∑ c, F c ≤ ∑ c, G c
                linarith
              · apply Finset.sum_le_sum
                intro c _
                obtain ⟨T, Ch, hNF, hP1, _, hP3⟩ := NF q c
                rw [hNF Rx, hNF Rb, hNF Sx, hNF Sb, hr1, hr2, hr3]
                have hrd : ∀ X : OCRState V, X.round = n → (∀ v, v ≠ x → X.tau v n = Rx.tau v n) →
                    Ch (fun v => X.tau v n) = Ch (fun v => Rx.tau v n) := by
                  intro X _ hX
                  apply hP3
                  intro v _ _ hv
                  apply hX
                  intro hvx; subst hvx; exact hxq (bitMem q _ _ hv)
                rw [hrd Rb hr2 (fun v _ => hT1 v n le_rfl), hrd Sx rfl (fun v hv => (hT2 v n le_rfl (Or.inl hv)).1),
                  hrd Sb hr3 (fun v hv => (hT2 v n le_rfl (Or.inl hv)).2)]
                set ch := Ch (fun v => Rx.tau v n)
                have hsame : ∀ G L : OCRState V, EqH G L → ∀ tG tL,
                    EqH (advanceOCR d G tG ch) (advanceOCR d L tL ch) := by
                  intro G L h tG tL
                  apply advEH G L tG tL ch ch h
                  rw [EHavail G L h]
                apply ih _ _ _ _ x b
                · show Rx.round + 1 = Sx.round + 1; rw [hr1]
                · show Rb.round + 1 = Sx.round + 1; rw [hr2]
                · show Sb.round + 1 = Sx.round + 1; rw [hr3]
                · show 1 ≤ Sx.round + 1; omega
                · exact hsame _ _ hEx _ _
                · exact hsame _ _ hEb _ _
                · intro h1 h2; exact ⟨hsame _ _ (hcr h1 h2).1 _ _, hsame _ _ (hcr h1 h2).2 _ _⟩
                · rw [adv0 _ _ _ (by omega) hEx.2.2.1]; exact hRx0
                · rw [adv0 _ _ _ (by omega) hEb.2.2.1]; exact hRb0
                · intro v r hr
                  change n + 1 ≤ r at hr
                  show T Rb.tau n v r = T Rx.tau n v r
                  rcases hP1 Rb.tau Rx.tau n v r with ⟨h1, h2⟩ | ⟨_, _, h3⟩
                  · rw [h1, h2]; exact hT1 v r (by omega)
                  · exact h3
                · intro v r hr hv
                  change n + 1 ≤ r at hr
                  show T Sx.tau n v r = T Rx.tau n v r ∧ T Sb.tau n v r = T Rx.tau n v r
                  constructor
                  · rcases hP1 Sx.tau Rx.tau n v r with ⟨h1, h2⟩ | ⟨_, _, h3⟩
                    · rw [h1, h2]; exact (hT2 v r (by omega) hv).1
                    · exact h3
                  · rcases hP1 Sb.tau Rx.tau n v r with ⟨h1, h2⟩ | ⟨_, _, h3⟩
                    · rw [h1, h2]; exact (hT2 v r (by omega) hv).2
                    · exact h3
                · intro r hr hrd'
                  change n + 1 ≤ r at hr
                  show T Rx.tau n x r = _ ∧ T Sx.tau n x r = _ ∧ T Sb.tau n x r = _
                  have e1 : ∀ t1 : V → ℕ → OCRStatus, T t1 n x r = t1 x r := by
                    intro t1
                    rcases hP1 t1 t1 n x r with ⟨h1, _⟩ | ⟨h1, _, _⟩
                    · exact h1
                    · exact absurd h1 hxq
                  rw [e1, e1, e1]; exact hT3 r (by omega) hrd'
          have hinit : ∀ (qs : List (Proposal V)) (x b : V) (tR tSx tSb : V → ℕ → OCRStatus), x ≠ b →
              (∀ v r, 1 ≤ r → tR v r = .unknown) →
              (∀ v r, 1 ≤ r → (v ≠ x ∨ d ≤ r) → tSx v r = .unknown ∧ tSb v r = .unknown) →
              (∀ r, 1 ≤ r → r < d → tSx x r = .selected ∧ tSb x r = .notSelected) →
              W (advanceOCR d (initialOCRState V) tR (some x)) qs + W (advanceOCR d (initialOCRState V) tR (some b)) qs ≤
                W (advanceOCR d (initialOCRState V) tSx (some x)) qs +
                  W (advanceOCR d (initialOCRState V) tSb (some b)) qs := by
            intro qs x b tR tSx tSb hxb h1 h2 h3
            have hI : EqH (initialOCRState V) (initialOCRState V) := ⟨rfl, rfl, rfl, rfl, fun t => Iff.rfl⟩
            have hav : ∀ v, ocrAvailable d (initialOCRState V) v := fun v t ht => absurd ht (Nat.not_lt_zero t)
            have hm0 : ∀ t v, (advanceOCR d (initialOCRState V) t (some v)).matchedAt[0]? = some (some v) := by
              intro t v
              obtain ⟨e, hm, he⟩ := advM (initialOCRState V) t (some v)
              have : e = some v := (he v).2 ⟨rfl, hav v⟩
              rw [hm, this]; rfl
            have hsame : ∀ tG tL v, EqH (advanceOCR d (initialOCRState V) tG (some v))
                (advanceOCR d (initialOCRState V) tL (some v)) :=
              fun tG tL v => advEH _ _ tG tL _ _ hI Iff.rfl
            apply quad qs (advanceOCR d (initialOCRState V) tR (some x)) (advanceOCR d (initialOCRState V) tR (some b))
              (advanceOCR d (initialOCRState V) tSx (some x)) (advanceOCR d (initialOCRState V) tSb (some b))
              x b rfl rfl rfl le_rfl (hsame _ _ _) (hsame _ _ _)
            · intro hix hib
              exact ⟨advEH _ _ _ _ _ _ hI ⟨fun h => absurd (Option.some.inj h.1).symm hix,
                  fun h => absurd (Option.some.inj h.1).symm hib⟩,
                advEH _ _ _ _ _ _ hI ⟨fun h => absurd (Option.some.inj h.1).symm hib,
                  fun h => absurd (Option.some.inj h.1).symm hix⟩⟩
            · exact hm0 _ _
            · exact hm0 _ _
            · intro v r _; rfl
            · intro v r hr hv
              change 1 ≤ r at hr
              show tSx v r = tR v r ∧ tSb v r = tR v r
              rw [h1 v r hr]; exact h2 v r hr hv
            · intro r hr hrd
              change 1 ≤ r at hr
              show tR x r = _ ∧ tSx x r = _ ∧ tSb x r = _
              exact ⟨h1 x r hr, h3 r hr hrd⟩
          have keyW : ∀ (q0 : Proposal V) (qs : List (Proposal V)), (proposalAt (q0 :: qs) 0).card = 2 →
              ∀ s : Bool, ∑ f : Bool, W (ocrStep d (initialOCRState V) q0 ⟨false, f, s⟩) qs ≤
                ∑ f : Bool, W (ocrStep d (initialOCRState V) q0 ⟨true, f, s⟩) qs := by
            intro q0 qs hq s
            have hcard : q0.vertices.card = 2 := by simpa [proposalAt] using hq
            have hl : (orderedProposal q0).length = 2 := by simp [orderedProposal, hcard]
            obtain ⟨a1, a2, hxs⟩ : ∃ a1 a2, orderedProposal q0 = [a1, a2] := by
              rcases h : orderedProposal q0 with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, l⟩⟩⟩ <;> rw [h] at hl <;>
                simp at hl
              exact ⟨a1, a2, rfl⟩
            have hne : a1 ≠ a2 := by
              have hnd : (orderedProposal q0).Nodup := Finset.sort_nodup _ _
              rw [hxs] at hnd; simpa using hnd
            rw [Fintype.sum_bool, Fintype.sum_bool]
            simp only [stepRecv _ q0 a1 a2 _ s hxs, stepSend _ q0 a1 a2 _ s hxs]
            have hIt : ∀ v r, (initialOCRState V).tau v r = .unknown := fun _ _ => rfl
            have hIr : (initialOCRState V).round = 0 := rfl
            simp only [hIt, hIr]
            have hR : ∀ v r, 1 ≤ r → setTauInterval (setTauInterval (initialOCRState V).tau a1 0 d .unknown)
                a2 0 d .unknown v r = .unknown := by
              intro v r _; simp only [setTauInterval]; split_ifs <;> rfl
            have tF1 : ∀ (x b : V) (σ : OCRStatus) (v : V) (r : ℕ), 1 ≤ r → (v ≠ x ∨ d ≤ r) →
                setTauInterval (setTauInterval (initialOCRState V).tau b 0 d .unknown) x 0 d σ v r = .unknown := by
              intro x b σ v r hr hv
              simp only [setTauInterval]
              rw [if_neg (by rintro ⟨h1, _, h3⟩; rcases hv with hv | hv; exact hv h1; omega)]
              split_ifs <;> rfl
            have tF2 : ∀ (x b : V) (σ : OCRStatus) (r : ℕ), 1 ≤ r → r < d →
                setTauInterval (setTauInterval (initialOCRState V).tau b 0 d .unknown) x 0 d σ x r = σ := by
              intro x b σ r hr hrd
              simp [setTauInterval, show 0 < r by omega, show r < 0 + d by omega]; intro h; omega
            cases s
            · have k := hinit qs a1 a2 _
                (setTauInterval (setTauInterval (initialOCRState V).tau a2 0 d .unknown) a1 0 d .selected)
                (setTauInterval (setTauInterval (initialOCRState V).tau a2 0 d .unknown) a1 0 d .notSelected)
                hne hR (fun v r hr hv => ⟨tF1 _ _ _ v r hr hv, tF1 _ _ _ v r hr hv⟩)
                (fun r hr hrd => ⟨tF2 _ _ _ r hr hrd, tF2 _ _ _ r hr hrd⟩)
              simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true] at ⊢
              linarith
            · have k := hinit qs a2 a1 _
                (setTauInterval (setTauInterval (initialOCRState V).tau a1 0 d .unknown) a2 0 d .selected)
                (setTauInterval (setTauInterval (initialOCRState V).tau a1 0 d .unknown) a2 0 d .notSelected)
                (Ne.symm hne) hR (fun v r hr hv => ⟨tF1 _ _ _ v r hr hv, tF1 _ _ _ v r hr hv⟩)
                (fun r hr hrd => ⟨tF2 _ _ _ r hr hrd, tF2 _ _ _ r hr hrd⟩)
              simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true] at ⊢
              linarith
          intro q0 qs hq s
          exact keyW q0 qs hq s
      match Q, hfirst with
      | [], h => simp [proposalAt] at h
      | q0 :: qs, h =>
      have key' := key q0 qs h
      -- decomposition of sums over seeds
      have hdec : ∀ H : (Fin (qs.length + 1) → OCRCoins) → ℝ,
          ∑ ω, H ω = ∑ c : OCRCoins, ∑ ω' : Fin qs.length → OCRCoins, H (Fin.cons c ω') := by
        intro H
        rw [← (Fin.consEquiv (fun _ => OCRCoins)).sum_comp, Fintype.sum_prod_type]
        rfl
      have hrun : ∀ c (ω' : Fin qs.length → OCRCoins),
          OCRRun d (q0 :: qs) (Fin.cons c ω') =
            ocrRunList d (ocrStep d (initialOCRState V) q0 c) qs (List.ofFn ω') := by
        intro c ω'
        simp [OCRRun, List.ofFn_succ, ocrRunList]
      let e3 : Bool × Bool × Bool ≃ OCRCoins :=
        { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
          invFun := fun c => (c.sender, c.first, c.second)
          left_inv := fun p => rfl
          right_inv := fun c => rfl }
      have hC : ∀ H : OCRCoins → ℝ, ∑ c, H c =
          ∑ a : Bool, ∑ b : Bool, ∑ s : Bool, H ⟨a, b, s⟩ := by
        intro H
        rw [← e3.sum_comp, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rfl
      set G : OCRCoins → ℝ := fun c => ∑ ω' : Fin qs.length → OCRCoins,
        ((ocrRunList d (ocrStep d (initialOCRState V) q0 c) qs (List.ofFn ω')).matchedAt.count (some i) : ℝ) with hG
      set K : ℝ := ∑ ω' : Fin qs.length → OCRCoins, (1 : ℝ) with hK
      have hKpos : 0 < K := by
        rw [hK]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact_mod_cast Fintype.card_pos
      have hcard : ((Fintype.card (Fin (q0 :: qs).length → OCRCoins) : ℕ) : ℝ) = 8 * K := by
        have : ((Fintype.card (Fin (q0 :: qs).length → OCRCoins) : ℕ) : ℝ) =
            ∑ ω : Fin (qs.length + 1) → OCRCoins, (1 : ℝ) := by simp
        rw [this, hdec, hC]
        simp [Fintype.sum_bool, hK]; ring
      have htot : ∑ ω : Fin (q0 :: qs).length → OCRCoins,
          ((OCRRun d (q0 :: qs) ω).matchedAt.count (some i) : ℝ) =
          ∑ a : Bool, ∑ b : Bool, ∑ s : Bool, G ⟨a, b, s⟩ := by
        show ∑ ω : Fin (qs.length + 1) → OCRCoins, _ = _
        rw [hdec, hC]
        simp only [hrun, hG]
      have hrole : ∀ b : Bool,
          (∑ ω ∈ roleSeeds (q0 :: qs) b, ((OCRRun d (q0 :: qs) ω).matchedAt.count (some i) : ℝ))
            = ∑ f : Bool, ∑ s : Bool, G ⟨b, f, s⟩ ∧
          ((roleSeeds (q0 :: qs) b).card : ℝ) = 4 * K := by
        intro b
        constructor
        · simp only [roleSeeds]
          rw [Finset.sum_filter]
          show ∑ ω : Fin (qs.length + 1) → OCRCoins, _ = _
          rw [hdec, hC]
          cases b <;> simp [hrun, hG, Fintype.sum_bool]
        · simp only [roleSeeds]
          rw [Finset.card_filter]
          push_cast
          show ∑ ω : Fin (qs.length + 1) → OCRCoins, _ = _
          rw [hdec, hC]
          cases b <;> simp [Fintype.sum_bool, hK] <;> ring
      obtain ⟨hT1, hT2⟩ := hrole true
      obtain ⟨hF1, hF2⟩ := hrole false
      have hneT : (roleSeeds (q0 :: qs) true).card ≠ 0 := by
        intro h0; rw [h0] at hT2; simp at hT2; linarith
      have hneF : (roleSeeds (q0 :: qs) false).card ≠ 0 := by
        intro h0; rw [h0] at hF2; simp at hF2; linarith
      have k1 := key' true
      have k2 := key' false
      simp only [Fintype.sum_bool] at k1 k2 hT1 hF1 htot
      simp only [muReceiver, muSender, mu, muGivenFirstRole, finiteExpectation, hneT, hneF,
        if_false, hT1, hF1, hT2, hF2, htot, hcard]
      simp only [hG] at *
      constructor
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
