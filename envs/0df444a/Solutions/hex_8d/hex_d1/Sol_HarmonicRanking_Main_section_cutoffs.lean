-- Prove2me | solution 1 for HarmonicRanking.Main.section_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:10:43.468523+00:00
-- url     : https://prove2.me/submissions/e6a3b874-a167-42dc-8ced-5f820db8441e

import Definitions.hex_68.hex_5f.Def_HarmonicRanking_Main_Cutoffs

set_option autoImplicit false

namespace Sol_HR_section_cutoffs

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


/-- Generic combinatorial core: lowering the rank of `z` keeps `w` ahead of `z`. -/
theorem comb (E : Finset (L × R)) (o o' : ScanOrder L R) (w z : L ⊕ R)
    (hA : ∀ e f, ¬ incident e z → ¬ incident f z →
      (position o' e < position o' f ↔ position o e < position o f))
    (hB : ∀ e f, incident e z → ¬ incident f z → position o e < position o f →
      position o' e < position o' f) :
    matchTime E o' w < matchTime E o' z →
    matchTime E o w < matchTime E o z := by
  classical
  intro hlt
  set S' := greedy E o'.edges with hS'
  set S := greedy E o.edges with hS
  set p := position o
  set p' := position o'
  obtain ⟨e, heS', heu, hpe⟩ := exists_of_matchTime_lt E o' _ _ hlt
  have hv' : ∀ g ∈ S', incident g z → p' e < p' g := by
    intro g hg hgv
    have h1 := matchTime_le E o' z g hg hgv
    rw [← hpe] at hlt
    exact WithTop.coe_lt_coe.1 (lt_of_lt_of_le hlt h1)
  have hev : ¬ incident e z := by
    intro h
    exact lt_irrefl _ (hv' e heS' h)
  have hB' : ∀ g f, incident g z → ¬ incident f z → p' f < p' g → p f < p g := by
    intro g f hg hf hlt'
    by_contra hc
    have hne : g ≠ f := by rintro rfl; exact hf hg
    have hpne : p g ≠ p f := fun h => hne (position_inj o g f h)
    have := hB g f hg hf (lt_of_le_of_ne (not_lt.1 hc) hpne)
    omega
  have key : ∀ n, ∀ f, p f = n → n ≤ p e →
      (¬ incident f z → (f ∈ S ↔ f ∈ S')) ∧ (incident f z → n < p e → f ∉ S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f hfn hfe
    have IH : ∀ h, p h < p f → (¬ incident h z → (h ∈ S ↔ h ∈ S')) ∧
        (incident h z → h ∉ S) := by
      intro h hh
      have := ih (p h) (hfn ▸ hh) h rfl (by omega)
      exact ⟨this.1, fun hv => this.2 hv (by omega)⟩
    refine ⟨fun hfv => ?_, fun hfv hlt' => ?_⟩
    · rw [greedy_charac E o f, greedy_charac E o' f]
      apply and_congr Iff.rfl
      constructor
      · intro hall h hh hlth
        by_cases hhv : incident h z
        · exfalso
          have hfe' : p' f ≤ p' e := by
            rcases eq_or_ne f e with rfl | hne
            · exact le_rfl
            · have : p f < p e := lt_of_le_of_ne (hfn ▸ hfe)
                (fun h => hne (position_inj o f e h))
              exact ((hA f e hfv hev).2 this).le
          have hl : p' h < p' f := hlth
          have := hv' h hh hhv; omega
        · have hlt2 : p h < p f := (hA h f hhv hfv).1 hlth
          exact hall h ((IH h hlt2).1 hhv |>.2 hh) hlt2
      · intro hall h hh hlth
        by_cases hhv : incident h z
        · exact absurd hh ((IH h hlth).2 hhv)
        · have hlt2 : p' h < p' f := (hA h f hhv hfv).2 hlth
          exact hall h ((IH h hlth).1 hhv |>.1 hh) hlt2
    · have hfe' : p' f < p' e := hB f e hfv hev (hfn ▸ hlt')
      intro hfS
      have hfS' : f ∉ S' := fun h => by have := hv' f h hfv; omega
      have hfE : f ∈ E := ((greedy_charac E o f).1 hfS).1
      rw [greedy_charac E o' f] at hfS'
      push Not at hfS'
      obtain ⟨h, hhS', hlth, hconf⟩ := hfS' hfE
      have hhv : ¬ incident h z := by
        intro hhv; have hl : p' h < p' f := hlth
        have := hv' h hhS' hhv; omega
      have hlt2 : p h < p f := hB' f h hfv hhv hlth
      have hhS : h ∈ S := ((IH h hlt2).1 hhv).2 hhS'
      have := ((greedy_charac E o f).1 hfS).2 h hhS hlt2
      by_cases h1 : h.1 = f.1
      · exact this.1 h1
      · exact this.2 (hconf h1)
  have heS : e ∈ S := ((key (p e) e rfl le_rfl).1 hev).2 heS'
  calc matchTime E o w ≤ (p e : WithTop ℕ) := matchTime_le E o _ e heS heu
    _ < matchTime E o z := by
        apply lt_matchTime
        intro g hg hgi
        have hne : g ≠ e := by rintro rfl; exact hev hgi
        have hpne : p g ≠ p e := fun h => hne (position_inj o g e h)
        by_contra hc
        have hlt' : p g < p e := lt_of_le_of_ne (not_lt.1 hc) hpne
        exact (key (p g) g rfl hlt'.le).2 hgi hlt' hg

/-- Lowering the rank of `z` preserves "`w` is matched earlier than `z`". -/
theorem earlier_mono [DecidableEq (L ⊕ R)] {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (r : Ranks L R) (w z : L ⊕ R) (t : Rank)
    (ht : t ≤ r z) :
    earlier G τ (Function.update r z t) w z → earlier G τ r w z := by
  classical
  unfold earlier
  unfold Admissible at hτ
  obtain ⟨-, -, h3⟩ := hτ
  obtain ⟨hA, hB⟩ := h3 r z t ht
  have heq : ∀ (i1 i2 : DecidableEq (L ⊕ R)),
      @Function.update _ _ i1 r z t = @Function.update _ _ i2 r z t := by
    intro i1 i2; congr; exact Subsingleton.elim _ _
  rw [heq _ ‹DecidableEq (L ⊕ R)›] at hA hB
  exact comb G.realized (τ r) (τ (Function.update r z t)) w z hA hB

theorem monoA {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (u : L) (v : R) (x t t' : Rank)
    (htt : t ≤ t') :
    earlier G τ (targetRanks ρ u v x t) (Sum.inl u) (Sum.inr v) →
    earlier G τ (targetRanks ρ u v x t') (Sum.inl u) (Sum.inr v) := by
  classical
  have hupd : Function.update (targetRanks ρ u v x t') (Sum.inr v) t =
      targetRanks ρ u v x t := by
    funext a; simp only [targetRanks, Function.update_apply]; split_ifs <;> simp_all
  have hrv : t ≤ targetRanks ρ u v x t' (Sum.inr v) := by
    simp only [targetRanks, Function.update_apply]; simp [htt]
  intro hE
  rw [← hupd] at hE
  exact earlier_mono G τ hτ _ _ _ t hrv hE

theorem monoB {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (u : L) (v : R) (y t t' : Rank)
    (htt : t ≤ t') :
    earlier G τ (targetRanks ρ u v t y) (Sum.inr v) (Sum.inl u) →
    earlier G τ (targetRanks ρ u v t' y) (Sum.inr v) (Sum.inl u) := by
  classical
  have hupd : Function.update (targetRanks ρ u v t' y) (Sum.inl u) t =
      targetRanks ρ u v t y := by
    funext a; simp only [targetRanks, Function.update_apply]; split_ifs <;> simp_all
  have hrv : t ≤ targetRanks ρ u v t' y (Sum.inl u) := by
    simp only [targetRanks, Function.update_apply]; simp [htt]
  intro hE
  rw [← hupd] at hE
  exact earlier_mono G τ hτ _ _ _ t hrv hE

/-- Generic infimum facts for a cutoff `sInf (insert 1 {y | ∃ t : Rank, ↑t = y ∧ P t})`. -/
theorem cutoff_facts (P : Rank → Prop) (hP : ∀ t t' : Rank, t ≤ t' → P t → P t') :
    let c := sInf (insert (1 : ℝ) {y : ℝ | ∃ t : Rank, (t : ℝ) = y ∧ P t})
    c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ y : Rank, (c < y → P y) ∧ ((y : ℝ) < c → ¬ P y) := by
  intro c
  set T := insert (1 : ℝ) {y : ℝ | ∃ t : Rank, (t : ℝ) = y ∧ P t} with hT
  have hne : T.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have hbdd : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro a (rfl | ⟨t, rfl, -⟩)
    · norm_num
    · exact t.2.1
  refine ⟨⟨le_csInf hne ?_, csInf_le hbdd (Set.mem_insert _ _)⟩, fun y => ⟨?_, ?_⟩⟩
  · rintro a (rfl | ⟨t, rfl, -⟩)
    · norm_num
    · exact t.2.1
  · intro hc
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hc
    rcases ha with rfl | ⟨t, rfl, ht⟩
    · exact absurd y.2.2 (not_lt.2 hay.le)
    · exact hP t y (le_of_lt (show (t : ℝ) < y from hay)) ht
  · intro hc hy
    have : c ≤ y := csInf_le hbdd (Set.mem_insert_of_mem _ ⟨y, rfl, hy⟩)
    linarith

end Sol_HR_section_cutoffs

open HarmonicRanking.Main in
theorem solution
    {L R : Type*} [Fintype L] [Fintype R]
    (h : ℝ → ℝ) (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (hτ : Admissible h G.weight τ)
    (u : L) (v : R) (huv : (u,v) ∈ G.realized) (ρ : Ranks L R) :
    (∀ x : Rank, cutoffA G τ ρ u v x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ y : Rank,
        (cutoffA G τ ρ u v x < y →
          earlier G τ (targetRanks ρ u v x y) (Sum.inl u) (Sum.inr v)) ∧
        ((y : ℝ) < cutoffA G τ ρ u v x →
          matchTime G.realized (τ (targetRanks ρ u v x y)) (Sum.inr v) ≤
          matchTime G.realized (τ (targetRanks ρ u v x y)) (Sum.inl u))) ∧
    (∀ y : Rank, cutoffB G τ ρ u v y ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x : Rank,
        (cutoffB G τ ρ u v y < x →
          earlier G τ (targetRanks ρ u v x y) (Sum.inr v) (Sum.inl u)) ∧
        ((x : ℝ) < cutoffB G τ ρ u v y →
          matchTime G.realized (τ (targetRanks ρ u v x y)) (Sum.inl u) ≤
          matchTime G.realized (τ (targetRanks ρ u v x y)) (Sum.inr v))) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := Sol_HR_section_cutoffs.cutoff_facts
      (fun t => earlier G τ (targetRanks ρ u v x t) (Sum.inl u) (Sum.inr v))
      (fun t t' htt => Sol_HR_section_cutoffs.monoA G τ hτ ρ u v x t t' htt)
    refine ⟨h1, fun y => ⟨(h2 y).1, fun hy => ?_⟩⟩
    have := (h2 y).2 hy
    unfold earlier at this
    exact not_lt.1 this
  · obtain ⟨h1, h2⟩ := Sol_HR_section_cutoffs.cutoff_facts
      (fun t => earlier G τ (targetRanks ρ u v t y) (Sum.inr v) (Sum.inl u))
      (fun t t' htt => Sol_HR_section_cutoffs.monoB G τ hτ ρ u v y t t' htt)
    refine ⟨h1, fun x => ⟨(h2 x).1, fun hx => ?_⟩⟩
    have := (h2 x).2 hx
    unfold earlier at this
    exact not_lt.1 this
