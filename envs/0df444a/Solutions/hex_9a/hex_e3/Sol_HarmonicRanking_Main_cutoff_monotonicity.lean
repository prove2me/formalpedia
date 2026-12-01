-- Prove2me | solution 1 for HarmonicRanking.Main.cutoff_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:05:16.949273+00:00
-- url     : https://prove2.me/submissions/ab18c534-244f-42d9-bf39-dbbdc3ee0427

import Definitions.hex_68.hex_5f.Def_HarmonicRanking_Main_Cutoffs

set_option autoImplicit false

namespace Sol_HR_cutoff_monotonicity

open HarmonicRanking.Main

variable {L R : Type*}

section Fold

variable {inst : DecidableEq (L × R)} (E : Finset (L × R))
  (F : Finset (L × R) → L × R → Finset (L × R))
  (hF1 : ∀ M e, (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = insert e M)
  (hF2 : ∀ M e, ¬ (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = M)

include hF1 hF2 in
theorem fold_sub : ∀ (l : List (L × R)) (M : Finset (L × R)) (e : L × R),
    e ∈ l.foldl F M → e ∈ M ∨ e ∈ l := by
  intro l
  induction l with
  | nil => intro M e h; exact Or.inl h
  | cons x l ih =>
    intro M e h
    simp only [List.foldl_cons] at h
    rcases ih _ _ h with h | h
    · by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
      · rw [hF1 M x c] at h
        rcases Finset.mem_insert.1 h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · rw [hF2 M x c] at h
        exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

include hF1 hF2 in
theorem charac {_b : BEq (L × R)} [LawfulBEq (L × R)] (l : List (L × R)) (hl : l.Nodup) :
    ∀ e, e ∈ l.foldl F ∅ ↔ e ∈ l ∧ e ∈ E ∧ ∀ f ∈ l.foldl F ∅,
      l.idxOf f < l.idxOf e → f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  induction l using List.reverseRecOn with
  | nil => intro e; simp
  | append_singleton l x ih =>
    have hnd := hl
    rw [List.nodup_append] at hnd
    obtain ⟨hl', -, hxl⟩ := hnd
    have hx : x ∉ l := fun h => hxl x h x (List.mem_singleton_self _) rfl
    have ih := ih hl'
    have hsub : ∀ e ∈ l.foldl F ∅, e ∈ l := by
      intro e he
      rcases fold_sub E F hF1 hF2 l ∅ e he with h | h
      · exact absurd h (Finset.notMem_empty _)
      · exact h
    have hidx_x : (l ++ [x]).idxOf x = l.length := by
      rw [List.idxOf_append_of_notMem hx]; simp
    have hidx : ∀ e ∈ l, (l ++ [x]).idxOf e = l.idxOf e := fun e he =>
      List.idxOf_append_of_mem he
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set M := l.foldl F ∅ with hM
    have hxM : x ∉ M := fun h => hx (hsub x h)
    intro e
    by_cases hex : e = x
    · subst hex
      have hmemF : ∀ f ∈ F M e, f ≠ e → f ∈ M := by
        intro f hf hfe
        by_cases c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2
        · rw [hF1 M e c] at hf
          rcases Finset.mem_insert.1 hf with h | h
          · exact absurd h hfe
          · exact h
        · rwa [hF2 M e c] at hf
      constructor
      · intro he
        have c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
          by_contra c
          rw [hF2 M e c] at he
          exact hxM he
        refine ⟨by simp, c.1, fun f hf _ => ?_⟩
        by_cases hfe : f = e
        · subst hfe
          omega
        · exact c.2 f (hmemF f hf hfe)
      · rintro ⟨-, hE, hall⟩
        have c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
          refine ⟨hE, fun f hf => ?_⟩
          have hfl := hsub f hf
          have hfF : f ∈ F M e := by
            by_cases c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2
            · rw [hF1 M e c]; exact Finset.mem_insert_of_mem hf
            · rw [hF2 M e c]; exact hf
          apply hall f hfF
          rw [hidx f hfl, hidx_x]
          exact List.idxOf_lt_length_of_mem hfl
        rw [hF1 M e c]
        exact Finset.mem_insert_self _ _
    · -- e ≠ x
      have hFe : e ∈ F M x ↔ e ∈ M := by
        by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
        · rw [hF1 M x c, Finset.mem_insert]
          exact ⟨fun h => h.resolve_left hex, Or.inr⟩
        · rw [hF2 M x c]
      rw [hFe]
      constructor
      · intro he
        have hel := hsub e he
        obtain ⟨-, hE, hall⟩ := (ih e).1 he
        refine ⟨List.mem_append_left _ hel, hE, fun f hf hlt => ?_⟩
        by_cases hfx : f = x
        · subst hfx
          rw [hidx_x, hidx e hel] at hlt
          exact absurd (List.idxOf_lt_length_of_mem hel) (by omega)
        · have hfM : f ∈ M := by
            by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
            · rw [hF1 M x c] at hf
              exact (Finset.mem_insert.1 hf).resolve_left hfx
            · rwa [hF2 M x c] at hf
          rw [hidx f (hsub f hfM), hidx e hel] at hlt
          exact hall f hfM hlt
      · rintro ⟨hel, hE, hall⟩
        have hel' : e ∈ l := by
          rcases List.mem_append.1 hel with h | h
          · exact h
          · exact absurd (List.mem_singleton.1 h) hex
        refine (ih e).2 ⟨hel', hE, fun f hf hlt => ?_⟩
        have hfF : f ∈ F M x := by
          by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
          · rw [hF1 M x c]; exact Finset.mem_insert_of_mem hf
          · rw [hF2 M x c]; exact hf
        apply hall f hfF
        rw [hidx f (hsub f hf), hidx e hel']
        exact hlt

end Fold

variable [Fintype L] [Fintype R]

theorem greedy_charac (E : Finset (L × R)) (o : ScanOrder L R) (e : L × R) :
    e ∈ greedy E o.edges ↔ e ∈ E ∧ ∀ f ∈ greedy E o.edges,
      position o f < position o e → f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  classical
  unfold greedy position
  rw [charac (inst := _) E _ (fun M e h => if_pos h) (fun M e h => if_neg h)
    o.edges o.nodup e]
  exact ⟨fun h => h.2, fun h => ⟨o.complete e, h⟩⟩

omit [Fintype L] [Fintype R] in
theorem position_inj (o : ScanOrder L R) (e f : L × R) (h : position o e = position o f) :
    e = f := by
  classical
  unfold position at h
  exact (List.idxOf_inj (o.complete e)).1 h

theorem lt_matchTime (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R) (n : ℕ)
    (h : ∀ e ∈ greedy E o.edges, incident e z → n < position o e) :
    (n : WithTop ℕ) < matchTime E o z := by
  classical
  unfold matchTime
  have h1 : (((n + 1 : ℕ)) : WithTop ℕ) ≤ (greedy E o.edges).inf
      (fun e => if incident e z then (position o e : WithTop ℕ) else ⊤) := by
    apply Finset.le_inf
    intro e he
    split_ifs with hi
    · exact WithTop.coe_le_coe.2 (h e he hi)
    · exact le_top
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n)) h1

theorem matchTime_le (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R) (e : L × R)
    (he : e ∈ greedy E o.edges) (hi : incident e z) :
    matchTime E o z ≤ (position o e : WithTop ℕ) := by
  classical
  unfold matchTime
  refine (Finset.inf_le he).trans ?_
  rw [if_pos hi]

theorem exists_of_matchTime_lt (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R)
    (a : WithTop ℕ) (h : matchTime E o z < a) :
    ∃ e ∈ greedy E o.edges, incident e z ∧ (position o e : WithTop ℕ) = matchTime E o z := by
  classical
  have hne : matchTime E o z ≠ ⊤ := ne_top_of_lt h
  unfold matchTime at hne ⊢
  have hS : (greedy E o.edges).Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.inf_empty] at hne
    exact hne rfl
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf _ hS
    (fun e => if incident e z then (position o e : WithTop ℕ) else ⊤)
  rw [heq] at hne ⊢
  by_cases hi : incident e z
  · exact ⟨e, he, hi, by rw [if_pos hi]⟩
  · rw [if_neg hi] at hne; exact absurd rfl hne

omit [Fintype L] [Fintype R] in
theorem incident_inl (e : L × R) (u : L) : incident e (Sum.inl u) ↔ e.1 = u := by
  unfold incident
  constructor
  · rintro (h | h)
    · exact (Sum.inl_injective h).symm
    · exact absurd h Sum.inl_ne_inr
  · intro h; exact Or.inl (by rw [h])

omit [Fintype L] [Fintype R] in
theorem incident_inr (e : L × R) (v : R) : incident e (Sum.inr v) ↔ e.2 = v := by
  unfold incident
  constructor
  · rintro (h | h)
    · exact absurd h Sum.inr_ne_inl
    · exact (Sum.inr_injective h).symm
  · intro h; exact Or.inr (by rw [h])

/-- The combinatorial core. `o'` is the order at the lower rank of `v`, `o` at the higher. -/
theorem comb (E : Finset (L × R)) (o o' : ScanOrder L R) (u : L) (v : R)
    (hA : ∀ e f, e.2 ≠ v → f.2 ≠ v →
      (position o' e < position o' f ↔ position o e < position o f))
    (hB : ∀ e f, e.2 = v → f.2 ≠ v → position o e < position o f →
      position o' e < position o' f) :
    matchTime E o' (Sum.inl u) < matchTime E o' (Sum.inr v) →
    matchTime E o (Sum.inl u) < matchTime E o (Sum.inr v) := by
  classical
  intro hlt
  set S' := greedy E o'.edges with hS'
  set S := greedy E o.edges with hS
  set p := position o
  set p' := position o'
  obtain ⟨e, heS', heu, hpe⟩ := exists_of_matchTime_lt E o' _ _ hlt
  rw [incident_inl] at heu
  -- every `v`-edge of `S'` comes after `e` in `o'`
  have hv' : ∀ g ∈ S', g.2 = v → p' e < p' g := by
    intro g hg hgv
    have h1 := matchTime_le E o' (Sum.inr v) g hg ((incident_inr g v).2 hgv)
    rw [← hpe] at hlt
    exact WithTop.coe_lt_coe.1 (lt_of_lt_of_le hlt h1)
  have hev : e.2 ≠ v := by
    intro h
    exact lt_irrefl _ (hv' e heS' h)
  -- contrapositive of hB with distinctness
  have hB' : ∀ g f, g.2 = v → f.2 ≠ v → p' f < p' g → p f < p g := by
    intro g f hg hf hlt'
    by_contra hc
    have hne : g ≠ f := by rintro rfl; exact hf hg
    have hpne : p g ≠ p f := fun h => hne (position_inj o g f h)
    have := hB g f hg hf (lt_of_le_of_ne (not_lt.1 hc) hpne)
    omega
  -- the key induction
  have key : ∀ n, ∀ f, p f = n → n ≤ p e →
      (f.2 ≠ v → (f ∈ S ↔ f ∈ S')) ∧ (f.2 = v → n < p e → f ∉ S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f hfn hfe
    -- IH packaged
    have IH : ∀ h, p h < p f → (h.2 ≠ v → (h ∈ S ↔ h ∈ S')) ∧ (h.2 = v → h ∉ S) := by
      intro h hh
      have := ih (p h) (hfn ▸ hh) h rfl (by omega)
      exact ⟨this.1, fun hv => this.2 hv (by omega)⟩
    refine ⟨fun hfv => ?_, fun hfv hlt' => ?_⟩
    · -- non-`v` edge: same predecessors, same decision
      have hfe' : p' f ≤ p' e := by
        rcases eq_or_ne f e with rfl | hne
        · exact le_rfl
        · have : p f < p e := lt_of_le_of_ne (hfn ▸ hfe)
            (fun h => hne (position_inj o f e h))
          exact ((hA f e hfv hev).2 this).le
      rw [greedy_charac E o f, greedy_charac E o' f]
      apply and_congr Iff.rfl
      constructor
      · intro hall h hh hlth
        by_cases hhv : h.2 = v
        · exact absurd hh (fun hh => by
            have hl : p' h < p' f := hlth
            have := hv' h hh hhv; omega)
        · have hlt2 : p h < p f := (hA h f hhv hfv).1 hlth
          exact hall h ((IH h hlt2).1 hhv |>.2 hh) hlt2
      · intro hall h hh hlth
        by_cases hhv : h.2 = v
        · exact absurd hh ((IH h hlth).2 hhv)
        · have hlt2 : p' h < p' f := (hA h f hhv hfv).2 hlth
          exact hall h ((IH h hlth).1 hhv |>.1 hh) hlt2
    · -- `v`-edge before `e`: rejected in `o'` for a reason that persists
      have hfe' : p' f < p' e := hB f e hfv hev (hfn ▸ hlt')
      intro hfS
      have hfS' : f ∉ S' := fun h => by have := hv' f h hfv; omega
      have hfE : f ∈ E := ((greedy_charac E o f).1 hfS).1
      rw [greedy_charac E o' f] at hfS'
      push Not at hfS'
      obtain ⟨h, hhS', hlth, hconf⟩ := hfS' hfE
      have hhv : h.2 ≠ v := by
        intro hhv; have hl : p' h < p' f := hlth
        have := hv' h hhS' hhv; omega
      have hlt2 : p h < p f := hB' f h hfv hhv hlth
      have hhS : h ∈ S := ((IH h hlt2).1 hhv).2 hhS'
      have := ((greedy_charac E o f).1 hfS).2 h hhS hlt2
      by_cases h1 : h.1 = f.1
      · exact this.1 h1
      · exact this.2 (hconf h1)
  have heS : e ∈ S := ((key (p e) e rfl le_rfl).1 hev).2 heS'
  calc matchTime E o (Sum.inl u) ≤ (p e : WithTop ℕ) :=
        matchTime_le E o _ e heS ((incident_inl e u).2 heu)
    _ < matchTime E o (Sum.inr v) := by
        apply lt_matchTime
        intro g hg hgi
        rw [incident_inr] at hgi
        have hne : g ≠ e := by rintro rfl; exact hev hgi
        have hpne : p g ≠ p e := fun h => hne (position_inj o g e h)
        by_contra hc
        have hlt' : p g < p e := lt_of_le_of_ne (not_lt.1 hc) hpne
        exact (key (p g) g rfl hlt'.le).2 hgi hlt' hg

end Sol_HR_cutoff_monotonicity

open HarmonicRanking.Main in
theorem solution
    {L R : Type*} [Fintype L] [Fintype R]
    (h : ℝ → ℝ) (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (hτ : Admissible h G.weight τ)
    (u : L) (v : R) (huv : (u,v) ∈ G.realized)
    (ρ : Ranks L R) (t t' : Rank) (htt : t < t') :
    earlier G τ (targetRanks ρ u v (ρ (Sum.inl u)) t) (Sum.inl u) (Sum.inr v) →
    earlier G τ (targetRanks ρ u v (ρ (Sum.inl u)) t') (Sum.inl u) (Sum.inr v) := by
  classical
  unfold earlier
  set x := ρ (Sum.inl u)
  set r := targetRanks ρ u v x t' with hr
  set r' := targetRanks ρ u v x t with hr'
  have hupd : Function.update r (Sum.inr v) t = r' := by
    simp only [hr, hr', targetRanks]
    exact Function.update_idem _ _ _
  have hrv : t ≤ r (Sum.inr v) := by
    simp only [hr, targetRanks, Function.update_self]
    exact htt.le
  unfold Admissible at hτ
  obtain ⟨-, -, h3⟩ := hτ
  obtain ⟨hA, hB⟩ := h3 r (Sum.inr v) t hrv
  simp only [hupd] at hA hB
  apply Sol_HR_cutoff_monotonicity.comb G.realized (τ r) (τ r') u v
  · intro e f he hf
    exact hA e f (fun hi => he ((Sol_HR_cutoff_monotonicity.incident_inr e v).1 hi))
      (fun hi => hf ((Sol_HR_cutoff_monotonicity.incident_inr f v).1 hi))
  · intro e f he hf hlt
    exact hB e f ((Sol_HR_cutoff_monotonicity.incident_inr e v).2 he)
      (fun hi => hf ((Sol_HR_cutoff_monotonicity.incident_inr f v).1 hi)) hlt
