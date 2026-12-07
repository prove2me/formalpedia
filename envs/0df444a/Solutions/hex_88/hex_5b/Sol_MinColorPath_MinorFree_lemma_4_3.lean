-- Prove2me | solution 1 for MinColorPath.MinorFree.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:33:19.576503+00:00
-- url     : https://prove2.me/submissions/6c77077b-741b-44cb-b0ed-adb967d2b2bb

import Mathlib
import Definitions.hex_e1.hex_b9.Def_MinColorPath_MinorFree_CombineFilter

set_option autoImplicit false

namespace MCP43

def IsRun (M : ℕ → Prop) (r e : ℕ) : Prop :=
  r ≤ e ∧ (∀ m, r ≤ m → m ≤ e → M m) ∧ (r = 0 ∨ ¬ M (r - 1)) ∧ ¬ M (e + 1)

theorem run_exists (M : ℕ → Prop) (N : ℕ) (hN : ∀ k, M k → k < N) (k : ℕ) (hk : M k) :
    ∃ r e, IsRun M r e ∧ r ≤ k ∧ k ≤ e := by
  classical
  have hS : ∃ r, r ≤ k ∧ ∀ m, r ≤ m → m ≤ k → M m :=
    ⟨k, le_rfl, fun m h1 h2 => by rw [le_antisymm h2 h1]; exact hk⟩
  have hD : ∃ d, ¬ M (k + d + 1) := ⟨N, fun h => by have := hN _ h; omega⟩
  set r := Nat.find hS with hr
  set d := Nat.find hD with hd
  obtain ⟨hrk, hrM⟩ := Nat.find_spec hS
  have hdM : ¬ M (k + d + 1) := Nat.find_spec hD
  have hlt : ∀ d' < d, M (k + d' + 1) := fun d' h => by
    have := Nat.find_min hD h; push Not at this; exact this
  refine ⟨r, k + d, ⟨by omega, fun m h1 h2 => ?_, ?_, hdM⟩, hrk, by omega⟩
  · by_cases hmk : m ≤ k
    · exact hrM m h1 hmk
    · have := hlt (m - k - 1) (by omega)
      have e : k + (m - k - 1) + 1 = m := by omega
      rwa [e] at this
  · by_cases h0 : r = 0
    · exact Or.inl h0
    · right
      intro hM
      have hmin := Nat.find_min hS (show r - 1 < r by omega)
      apply hmin
      refine ⟨by omega, fun m h1 h2 => ?_⟩
      by_cases hm : m = r - 1
      · rw [hm]; exact hM
      · exact hrM m (by omega) h2

theorem run_unique (M : ℕ → Prop) (r e r' e' k : ℕ) (h : IsRun M r e) (h' : IsRun M r' e')
    (hk : r ≤ k ∧ k ≤ e) (hk' : r' ≤ k ∧ k ≤ e') : r = r' ∧ e = e' := by
  obtain ⟨_, hm, hl, hr⟩ := h
  obtain ⟨_, hm', hl', hr'⟩ := h'
  constructor
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rcases hl' with h0 | h0
      · omega
      · exact h0 (hm (r' - 1) (by omega) (by omega))
    · rcases hl with h0 | h0
      · omega
      · exact h0 (hm' (r - 1) (by omega) (by omega))
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hr (hm' (e + 1) (by omega) (by omega))
    · exact hr' (hm (e' + 1) (by omega) (by omega))

section main

variable {α : Type} (a : ℕ → α) (F : α → Prop) (Z : α → α → Prop)
  (Ztrans : ∀ x y z, Z x y → Z y z → Z x z) (Zsymm : ∀ x y, Z x y → Z y x)
  (ZF : ∀ x y, Z x y → F x ∧ F y)

include Ztrans in
theorem chain_unit (i j : ℕ)
    (hunit : ∀ k, i ≤ k → k < j → F (a k) → F (a (k + 1)) → Z (a k) (a (k + 1)))
    (Zrefl : ∀ x, F x → Z x x) (p q : ℕ) (hip : i ≤ p) (hpq : p ≤ q) (hqj : q ≤ j)
    (hF : ∀ m, p ≤ m → m ≤ q → F (a m)) : Z (a p) (a q) := by
  induction q, hpq using Nat.le_induction with
  | base => exact Zrefl _ (hF p le_rfl le_rfl)
  | succ q hpq ih =>
    have h1 := ih (by omega) (fun m h1 h2 => hF m h1 (by omega))
    exact Ztrans _ _ _ h1 (hunit q (by omega) (by omega) (hF q (by omega) (by omega))
      (hF (q + 1) (by omega) le_rfl))

include Ztrans Zsymm ZF in
theorem chain_main (Zrefl : ∀ x, F x → Z x x) (M1 M2 B : ℕ → Prop) (i j N : ℕ) (hij : i ≤ j)
    (hN1 : ∀ k, M1 k → k < N) (hN2 : ∀ k, M2 k → k < N)
    (hcov : ∀ k, i ≤ k → k ≤ j → B k ∨ M1 k ∨ M2 k)
    (hboth : ∀ k, i ≤ k → k ≤ j → M1 k → M2 k → B k)
    (hBF : ∀ k, i ≤ k → k ≤ j → B k → F (a k))
    (hrun1 : ∀ r e, IsRun M1 r e → i ≤ r → e ≤ j → Z (a r) (a e))
    (hrun2 : ∀ r e, IsRun M2 r e → i ≤ r → e ≤ j → Z (a r) (a e))
    (hleft1 : 0 < i → ¬ M1 (i - 1)) (hleft2 : 0 < i → ¬ M2 (i - 1))
    (hright1 : ¬ M1 (j + 1)) (hright2 : ¬ M2 (j + 1))
    (hunit : ∀ k, i ≤ k → k < j → F (a k) → F (a (k + 1)) → Z (a k) (a (k + 1))) :
    Z (a i) (a j) := by
  -- a run containing a position of [i, j] lies inside [i, j]
  let Run : ℕ → ℕ → ℕ → Prop := fun k r e => (IsRun M1 r e ∨ IsRun M2 r e) ∧ r ≤ k ∧ k ≤ e
  have inside : ∀ k r e, i ≤ k → k ≤ j → Run k r e → i ≤ r ∧ e ≤ j := by
    intro k r e hik hkj ⟨hR, hrk, hke⟩
    rcases hR with ⟨_, hm, _, _⟩ | ⟨_, hm, _, _⟩
    · constructor
      · by_contra h; exact hleft1 (by omega) (hm (i - 1) (by omega) (by omega))
      · by_contra h; exact hright1 (hm (j + 1) (by omega) (by omega))
    · constructor
      · by_contra h; exact hleft2 (by omega) (hm (i - 1) (by omega) (by omega))
      · by_contra h; exact hright2 (hm (j + 1) (by omega) (by omega))
  have runZ : ∀ k r e, i ≤ k → k ≤ j → Run k r e → Z (a r) (a e) := by
    intro k r e hik hkj hR
    obtain ⟨h1, h2⟩ := inside k r e hik hkj hR
    rcases hR.1 with h | h
    · exact hrun1 r e h h1 h2
    · exact hrun2 r e h h1 h2
  let Inv : ℕ → Prop := fun k =>
    (¬ M1 k ∧ ¬ M2 k ∧ Z (a i) (a k)) ∨
      ∃ r e, Run k r e ∧ Z (a i) (a r) ∧ ∀ r' e', Run k r' e' → r ≤ r'
  -- starting fresh at k + 1 from a good position k when no run through k + 1 starts ≤ k
  have fresh : ∀ k, i ≤ k → k < j → Z (a i) (a k) →
      (∀ r' e', Run (k + 1) r' e' → k + 1 ≤ r') → Inv (k + 1) := by
    intro k hik hkj hgood hno
    have hFk : F (a k) := (ZF _ _ hgood).2
    by_cases h1 : M1 (k + 1)
    · obtain ⟨r, e, hR, hr, he⟩ := run_exists M1 N hN1 (k + 1) h1
      have hRun : Run (k + 1) r e := ⟨Or.inl hR, hr, he⟩
      have hrk : r = k + 1 := le_antisymm hr (hno r e hRun)
      have hZr := runZ (k + 1) r e (by omega) (by omega) hRun
      have hF1 : F (a (k + 1)) := by rw [← hrk]; exact (ZF _ _ hZr).1
      refine Or.inr ⟨r, e, hRun, ?_, fun r' e' h' => hrk ▸ hno r' e' h'⟩
      rw [hrk]; exact Ztrans _ _ _ hgood (hunit k hik hkj hFk hF1)
    · by_cases h2 : M2 (k + 1)
      · obtain ⟨r, e, hR, hr, he⟩ := run_exists M2 N hN2 (k + 1) h2
        have hRun : Run (k + 1) r e := ⟨Or.inr hR, hr, he⟩
        have hrk : r = k + 1 := le_antisymm hr (hno r e hRun)
        have hZr := runZ (k + 1) r e (by omega) (by omega) hRun
        have hF1 : F (a (k + 1)) := by rw [← hrk]; exact (ZF _ _ hZr).1
        refine Or.inr ⟨r, e, hRun, ?_, fun r' e' h' => hrk ▸ hno r' e' h'⟩
        rw [hrk]; exact Ztrans _ _ _ hgood (hunit k hik hkj hFk hF1)
      · have hB : B (k + 1) := by
          rcases hcov (k + 1) (by omega) (by omega) with h | h | h
          · exact h
          · exact absurd h h1
          · exact absurd h h2
        have hF1 := hBF (k + 1) (by omega) (by omega) hB
        exact Or.inl ⟨h1, h2, Ztrans _ _ _ hgood (hunit k hik hkj hFk hF1)⟩
  have step : ∀ k, i ≤ k → k < j → Inv k → Inv (k + 1) := by
    intro k hik hkj hInv
    rcases hInv with ⟨n1, n2, hgood⟩ | ⟨r0, e0, hR0, hgood0, hmin⟩
    · apply fresh k hik hkj hgood
      intro r' e' h'
      by_contra hlt
      rcases h'.1 with h | h
      · exact n1 (h.2.1 k (by omega) (by omega))
      · exact n2 (h.2.1 k (by omega) (by omega))
    · by_cases hcont : k + 1 ≤ e0
      · refine Or.inr ⟨r0, e0, ⟨hR0.1, by omega, hcont⟩, hgood0, fun r' e' h' => ?_⟩
        by_cases hr' : r' ≤ k
        · exact hmin r' e' ⟨h'.1, hr', by omega⟩
        · omega
      · have he0 : e0 = k := by have := hR0.2.2; omega
        have hgoodk : Z (a i) (a k) := by
          have := runZ k r0 e0 hik (by omega) hR0
          rw [he0] at this
          exact Ztrans _ _ _ hgood0 this
        by_cases hex : ∃ r' e', Run (k + 1) r' e' ∧ r' ≤ k
        · obtain ⟨r', e', h', hr'k⟩ := hex
          have hRk' : Run k r' e' := ⟨h'.1, hr'k, by have := h'.2.2; omega⟩
          have hr0r' : r0 ≤ r' := hmin r' e' hRk'
          -- positions [r', k] lie in both runs, hence in β(x)
          have hdiff : ∀ m, r' ≤ m → m ≤ k → M1 m ∧ M2 m := by
            intro m h1 h2
            rcases hR0.1 with hA | hA <;> rcases h'.1 with hB' | hB'
            · exfalso
              have := run_unique M1 r0 e0 r' e' k hA hB' ⟨hR0.2.1, hR0.2.2⟩ ⟨hr'k, by omega⟩
              omega
            · exact ⟨hA.2.1 m (by omega) (by omega), hB'.2.1 m h1 (by have := h'.2.2; omega)⟩
            · exact ⟨hB'.2.1 m h1 (by have := h'.2.2; omega), hA.2.1 m (by omega) (by omega)⟩
            · exfalso
              have := run_unique M2 r0 e0 r' e' k hA hB' ⟨hR0.2.1, hR0.2.2⟩ ⟨hr'k, by omega⟩
              omega
          have hir' : i ≤ r' := (inside k r' e' hik (by omega) hRk').1
          have hZr'k : Z (a r') (a k) := chain_unit a F Z Ztrans i j hunit Zrefl r' k hir' hr'k
            (by omega) (fun m h1 h2 => hBF m (by omega) (by omega)
              (hboth m (by omega) (by omega) (hdiff m h1 h2).1 (hdiff m h1 h2).2))
          refine Or.inr ⟨r', e', h', Ztrans _ _ _ hgoodk (Zsymm _ _ hZr'k), fun r'' e'' h'' => ?_⟩
          by_cases hr'' : r'' ≤ k
          · have hRk'' : Run k r'' e'' := ⟨h''.1, hr'', by have := h''.2.2; omega⟩
            -- the run h'' is of the type of h' (the run of type of R0 ends at k)
            rcases h''.1 with hC | hC <;> rcases h'.1 with hB' | hB'
            · exact le_of_eq (run_unique M1 r' e' r'' e'' k hB' hC ⟨hr'k, by have := h'.2.2; omega⟩
                ⟨hr'', by have := h''.2.2; omega⟩).1
            · exfalso
              rcases hR0.1 with hA | hA
              · have := run_unique M1 r0 e0 r'' e'' k hA hC ⟨hR0.2.1, hR0.2.2⟩
                  ⟨hr'', by have := h''.2.2; omega⟩
                have := h''.2.2; omega
              · have := run_unique M2 r0 e0 r' e' k hA hB' ⟨hR0.2.1, hR0.2.2⟩ ⟨hr'k, by omega⟩
                have := h'.2.2; omega
            · exfalso
              rcases hR0.1 with hA | hA
              · have := run_unique M1 r0 e0 r' e' k hA hB' ⟨hR0.2.1, hR0.2.2⟩ ⟨hr'k, by omega⟩
                have := h'.2.2; omega
              · have := run_unique M2 r0 e0 r'' e'' k hA hC ⟨hR0.2.1, hR0.2.2⟩
                  ⟨hr'', by have := h''.2.2; omega⟩
                have := h''.2.2; omega
            · exact le_of_eq (run_unique M2 r' e' r'' e'' k hB' hC ⟨hr'k, by have := h'.2.2; omega⟩
                ⟨hr'', by have := h''.2.2; omega⟩).1
          · omega
        · push Not at hex
          exact fresh k hik hkj hgoodk (fun r' e' h' => hex r' e' h')
  have base : Inv i := by
    by_cases h1 : M1 i
    · obtain ⟨r, e, hR, hr, he⟩ := run_exists M1 N hN1 i h1
      have hRun : Run i r e := ⟨Or.inl hR, hr, he⟩
      have hri : r = i := le_antisymm hr (inside i r e le_rfl hij hRun).1
      have hZ := runZ i r e le_rfl hij hRun
      refine Or.inr ⟨r, e, hRun, ?_, fun r' e' h' => ?_⟩
      · rw [hri]; exact Zrefl _ (hri ▸ (ZF _ _ hZ).1)
      · rw [hri]; exact (inside i r' e' le_rfl hij h').1
    · by_cases h2 : M2 i
      · obtain ⟨r, e, hR, hr, he⟩ := run_exists M2 N hN2 i h2
        have hRun : Run i r e := ⟨Or.inr hR, hr, he⟩
        have hri : r = i := le_antisymm hr (inside i r e le_rfl hij hRun).1
        have hZ := runZ i r e le_rfl hij hRun
        refine Or.inr ⟨r, e, hRun, ?_, fun r' e' h' => ?_⟩
        · rw [hri]; exact Zrefl _ (hri ▸ (ZF _ _ hZ).1)
        · rw [hri]; exact (inside i r' e' le_rfl hij h').1
      · have hB : B i := by
          rcases hcov i le_rfl hij with h | h | h
          · exact h
          · exact absurd h h1
          · exact absurd h h2
        exact Or.inl ⟨h1, h2, Zrefl _ (hBF i le_rfl hij hB)⟩
  have all : ∀ k, i ≤ k → k ≤ j → Inv k := by
    intro k hik hkj
    induction k, hik using Nat.le_induction with
    | base => exact base
    | succ k hik ih => exact step k hik (by omega) (ih (by omega))
  rcases all j hij le_rfl with ⟨_, _, h⟩ | ⟨r, e, hR, hg, _⟩
  · exact h
  · have hej : e = j := le_antisymm (inside j r e hij le_rfl hR).2 hR.2.2
    have := runZ j r e hij le_rfl hR
    rw [hej] at this
    exact Ztrans _ _ _ hg this

end main

end MCP43

namespace MCP43T

variable {T : Type} [DecidableEq T] (t : SimpleGraph T) (root : T)

def InSub (x y : T) : Prop := ∃ p : t.Walk root y, p.IsPath ∧ x ∈ p.support

variable {t root}

theorem uniq (ht : t.IsAcyclic) {u v : T} (p q : t.Walk u v) (hp : p.IsPath) (hq : q.IsPath) :
    p = q :=
  Subtype.mk.inj (ht.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq⟩)

theorem insub_any (ht : t.IsAcyclic) {x y : T} (h : InSub t root x y) (q : t.Walk root y)
    (hq : q.IsPath) : x ∈ q.support := by
  obtain ⟨p, hp, hx⟩ := h
  rwa [uniq ht p q hp hq] at hx

theorem sub_child (ht : t.IsAcyclic) {x c y : T} (hc : InSub t root x c) (hy : InSub t root c y) :
    InSub t root x y := by
  obtain ⟨p, hp, hcp⟩ := hy
  refine ⟨p, hp, ?_⟩
  have h1 := insub_any ht hc (p.takeUntil c hcp) (hp.takeUntil hcp)
  exact p.support_takeUntil_subset_support hcp h1

theorem child_of_sub {x y : T} (h : InSub t root x y) (hne : y ≠ x) :
    ∃ c, t.Adj x c ∧ InSub t root x c ∧ InSub t root c y := by
  obtain ⟨p, hp, hx⟩ := h
  have hspec := p.take_spec hx
  obtain ⟨c, hadj, q', hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm hne) (p.dropUntil x hx)
  rw [hq] at hspec
  have hw : (((p.takeUntil x hx).concat hadj).append q') = p := by
    rw [SimpleGraph.Walk.concat_append]; exact hspec
  refine ⟨c, hadj, ⟨(p.takeUntil x hx).concat hadj, ?_, ?_⟩, ⟨p, hp, ?_⟩⟩
  · exact (hw ▸ hp).of_append_left
  · rw [SimpleGraph.Walk.support_concat]; simp
  · rw [← hspec, SimpleGraph.Walk.support_append]; simp

theorem sep (ht : t.IsAcyclic) {x x' x'' y' y'' : T} (h' : t.Adj x x') (h'' : t.Adj x x'')
    (hne : x' ≠ x'') (hx' : InSub t root x x') (hx'' : InSub t root x x'')
    (hy' : InSub t root x' y')
    (hy''' : InSub t root x'' y'') :
    ∃ W : t.Walk y' y'', W.IsPath ∧ x ∈ W.support := by
  classical
  -- decompose a root path through a child `c` of `x` as `P_x ++ cons (x,c) R`
  have dec : ∀ (c y : T) (hc : t.Adj x c) (hxc : InSub t root x c) (hcy : InSub t root c y),
      ∃ A : t.Walk x y, A.IsPath ∧ A.edges.head? = some s(x, c) := by
    intro c y hc hxc hcy
    obtain ⟨p, hp, hcp⟩ := hcy
    have hP := hp.takeUntil hcp
    have hxin : x ∈ (p.takeUntil c hcp).support := insub_any ht hxc _ hP
    obtain ⟨px, -⟩ : ∃ px : t.Walk root x, px = (p.takeUntil c hcp).takeUntil x hxin := ⟨_, rfl⟩
    have hpx : ((p.takeUntil c hcp).takeUntil x hxin).IsPath := hP.takeUntil hxin
    have hcat := ht.path_concat hpx hP hc hxin
    have hspec := p.take_spec hcp
    rw [hcat, SimpleGraph.Walk.concat_append] at hspec
    refine ⟨SimpleGraph.Walk.cons hc (p.dropUntil c hcp), ?_, ?_⟩
    · exact (hspec ▸ hp).of_append_right
    · simp
  obtain ⟨A', hA', hA'h⟩ := dec x' y' h' hx' hy'
  obtain ⟨A'', hA'', hA''h⟩ := dec x'' y'' h'' hx'' hy'''
  refine ⟨A'.reverse.append A'', ?_, ?_⟩
  · rw [ht.isPath_iff_isChain, SimpleGraph.Walk.edges_append, List.isChain_append]
    refine ⟨(ht.isPath_iff_isChain _).1 hA'.reverse, (ht.isPath_iff_isChain _).1 hA'', ?_⟩
    intro e he f hf
    rw [SimpleGraph.Walk.edges_reverse, List.getLast?_reverse, hA'h] at he
    rw [hA''h] at hf
    simp only [Option.mem_def, Option.some.injEq] at he hf
    subst he hf
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hne h2
    · exact h''.ne h1
  · rw [SimpleGraph.Walk.support_append]
    simp

end MCP43T

namespace MinColorPath.MinorFree.MCP43G

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Joined in `G − Q` by a walk all of whose vertices lose all their colours. -/
def Zc (G : SimpleGraph V) (cl : V → Finset C) (Q : Finset C) (a b : V) : Prop :=
  ∃ w : G.Walk a b, ∀ u ∈ w.support, cl u \ Q = ∅

omit [DecidableEq V] [DecidableEq C] in
theorem colSet_empty (cl' : V → Finset C) (S : Finset V) (h : ∀ u ∈ S, cl' u = ∅) :
    colSet cl' S = ∅ := by
  classical
  unfold colSet
  refine Finset.eq_empty_of_forall_notMem fun col hcol => ?_
  obtain ⟨u, hu, hc⟩ := Finset.mem_biUnion.1 (by convert hcol)
  rw [h u hu] at hc
  simp at hc

omit [DecidableEq V] [DecidableEq C] in
theorem mem_colSet (cl' : V → Finset C) (S : Finset V) (u : V) (hu : u ∈ S) (col : C)
    (hc : col ∈ cl' u) : col ∈ colSet cl' S := by
  classical
  unfold colSet; convert Finset.mem_biUnion.2 ⟨u, hu, hc⟩

omit [DecidableEq V] [DecidableEq C] in
theorem colSet_empty' (cl' : V → Finset C) (S : Finset V) (h : colSet cl' S = ∅) :
    ∀ u ∈ S, cl' u = ∅ := by
  classical
  intro u hu
  refine Finset.eq_empty_of_forall_notMem fun col hcol => ?_
  have : col ∈ colSet cl' S := by
    unfold colSet; convert Finset.mem_biUnion.2 ⟨u, hu, hcol⟩
  rw [h] at this
  simp at this

omit [DecidableEq V] in
theorem cdist_zero_of {G : SimpleGraph V} {cl : V → Finset C} {Q : Finset C} {a b : V}
    (h : Zc G cl Q a b) : cdist G (fun v => cl v \ Q) a b = 0 := by
  classical
  obtain ⟨w, hw⟩ := h
  apply le_antisymm _ bot_le
  refine iInf₂_le_of_le w.bypass w.bypass_isPath ?_
  have : colLen (fun v => cl v \ Q) w.bypass = 0 := by
    unfold colLen
    rw [Finset.card_eq_zero]
    convert colSet_empty (fun v => cl v \ Q) _ (fun u hu => hw u
      (w.support_bypass_subset (List.mem_toFinset.1 hu)))
  rw [this]; rfl

omit [DecidableEq V] in
theorem Zc_of_cdist {G : SimpleGraph V} {cl : V → Finset C} {Q : Finset C} {a b : V}
    (h : cdist G (fun v => cl v \ Q) a b = 0) : Zc G cl Q a b := by
  classical
  by_contra hZ
  have h1 : (1 : ℕ∞) ≤ cdist G (fun v => cl v \ Q) a b := by
    refine le_iInf₂ fun p _ => ?_
    have hne : colLen (fun v => cl v \ Q) p ≠ 0 := by
      intro h0
      apply hZ
      refine ⟨p, fun u hu => ?_⟩
      unfold colLen at h0
      rw [Finset.card_eq_zero] at h0
      exact colSet_empty' _ _ h0 u (List.mem_toFinset.2 hu)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  rw [h] at h1
  exact absurd h1 (by norm_num)

theorem Zc_trans {G : SimpleGraph V} {cl : V → Finset C} {Q : Finset C} {a b c : V}
    (h1 : Zc G cl Q a b) (h2 : Zc G cl Q b c) : Zc G cl Q a c := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  refine ⟨w1.append w2, fun u hu => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hu
  rcases hu with hu | hu
  · exact hw1 u hu
  · exact hw2 u hu

theorem Zc_symm {G : SimpleGraph V} {cl : V → Finset C} {Q : Finset C} {a b : V}
    (h : Zc G cl Q a b) : Zc G cl Q b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, fun u hu => hw u (by simpa using hu)⟩

theorem Zc_F {G : SimpleGraph V} {cl : V → Finset C} {Q : Finset C} {a b : V}
    (h : Zc G cl Q a b) : cl a \ Q = ∅ ∧ cl b \ Q = ∅ := by
  obtain ⟨w, hw⟩ := h
  exact ⟨hw a w.start_mem_support, hw b w.end_mem_support⟩

theorem Zc_mono {G : SimpleGraph V} {cl : V → Finset C} {Q Q' : Finset C} {a b : V}
    (hQ : Q' ⊆ Q) (h : Zc G cl Q' a b) : Zc G cl Q a b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun u hu => ?_⟩
  have := hw u hu
  rw [Finset.sdiff_eq_empty_iff_subset] at this ⊢
  exact this.trans hQ

end MinColorPath.MinorFree.MCP43G

open MinColorPath.MinorFree MinColorPath.MinorFree.MCP43G MCP43 MCP43T in
/-- Lemma 4.3 (Min-Color Path, combine step). -/
theorem solution {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (P : Finset C) (cl : V → Finset C) (hG : IsColoredGraph G P cl)
    (s t : V) (w c : ℕ) (π : G.Walk s t) (hπ : π.IsPath) (𝒯 : RTD (pathDiag cl 0 π))
    (hbin : 𝒯.IsBinary) (hgood : IsGood 𝒯 w c)
    (x x' x'' : 𝒯.T) (hx' : x' ∈ 𝒯.children x) (hx'' : x'' ∈ 𝒯.children x) (hne : x' ≠ x'')
    (Q' Q'' : Finset C) (hQ' : Q' ⊆ P) (hQ'' : Q'' ⊆ P)
    (hcov' : Covers G cl 𝒯 Q' x') (hcov'' : Covers G cl 𝒯 Q'' x'') :
    Covers G cl 𝒯 (Q' ∪ Q'' ∪ colSet (diagCl cl π.toSubgraph) (𝒯.bag x)) x := by
  set Q := Q' ∪ Q'' ∪ colSet (diagCl cl π.toSubgraph) (𝒯.bag x) with hQdef
  have htd := 𝒯.isTD
  have hac : 𝒯.t.IsAcyclic := htd.1.IsAcyclic
  have hchild : ∀ y, y ∈ 𝒯.children x ↔ 𝒯.t.Adj x y ∧ InSub 𝒯.t 𝒯.root x y := by
    intro y; unfold RTD.children; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hsubtree : ∀ z y, y ∈ 𝒯.subtree z ↔ InSub 𝒯.t 𝒯.root z y := by
    intro z y; unfold RTD.subtree; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hgamma : ∀ z (d : DV cl π.toSubgraph), d ∈ 𝒯.gamma z ↔
      ∃ y, InSub 𝒯.t 𝒯.root z y ∧ d ∈ 𝒯.bag y := by
    intro z d; unfold RTD.gamma; rw [Finset.mem_biUnion]; simp only [hsubtree]
  obtain ⟨hadj', hin'⟩ := (hchild x').1 hx'
  obtain ⟨hadj'', hin''⟩ := (hchild x'').1 hx''
  have honly : ∀ y, y ∈ 𝒯.children x → y = x' ∨ y = x'' := by
    intro y hy
    by_contra hno
    push Not at hno
    have hsub : ({x', x'', y} : Finset 𝒯.T) ⊆ 𝒯.children x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hno.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hno.2]), Finset.card_singleton] at this
    have := hbin x
    omega
  -- tree facts on base vertices
  have F1 : ∀ v, baseIn (𝒯.gamma x) v →
      baseIn (𝒯.bag x) v ∨ baseIn (𝒯.gamma x') v ∨ baseIn (𝒯.gamma x'') v := by
    rintro v ⟨hv, hmem⟩
    obtain ⟨y, hy, hyb⟩ := (hgamma x _).1 hmem
    by_cases hyx : y = x
    · subst hyx; exact Or.inl ⟨hv, hyb⟩
    · obtain ⟨c', hc, hxc, hcy⟩ := child_of_sub hy hyx
      rcases honly c' ((hchild c').2 ⟨hc, hxc⟩) with rfl | rfl
      · exact Or.inr (Or.inl ⟨hv, (hgamma _ _).2 ⟨y, hcy, hyb⟩⟩)
      · exact Or.inr (Or.inr ⟨hv, (hgamma _ _).2 ⟨y, hcy, hyb⟩⟩)
  have F2 : ∀ v, baseIn (𝒯.gamma x') v → baseIn (𝒯.gamma x'') v → baseIn (𝒯.bag x) v := by
    rintro v ⟨hv, hm1⟩ ⟨hv2, hm2⟩
    obtain ⟨y1, hy1, hb1⟩ := (hgamma _ _).1 hm1
    obtain ⟨y2, hy2, hb2⟩ := (hgamma _ _).1 hm2
    obtain ⟨W, hW, hxW⟩ := sep hac hadj' hadj'' hne hin' hin'' hy1 hy2
    refine ⟨hv, htd.2.2.2 y1 x y2 W hW hxW (Finset.mem_inter.2 ⟨hb1, hb2⟩)⟩
  have F3 : ∀ z v, z ∈ 𝒯.children x → baseIn (𝒯.gamma z) v → baseIn (𝒯.gamma x) v := by
    rintro z v hz ⟨hv, hm⟩
    obtain ⟨y, hy, hb⟩ := (hgamma _ _).1 hm
    exact ⟨hv, (hgamma _ _).2 ⟨y, sub_child hac ((hchild z).1 hz).2 hy, hb⟩⟩
  refine ⟨Finset.subset_union_right, ?_⟩
  intro i j hseg
  -- positions
  let a : ℕ → V := fun k => π.support.getD k s
  have ha : ∀ k (hk : k < π.support.length), π.support.get ⟨k, hk⟩ = a k := by
    intro k hk; simp [a, List.getElem?_eq_getElem hk]
  let M : 𝒯.T → ℕ → Prop := fun z k => ∃ hk : k < π.support.length, baseIn (𝒯.gamma z) (π.support.get ⟨k, hk⟩)
  have hMN : ∀ z k, M z k → k < π.support.length := fun z k h => h.1
  have hBF : ∀ k, baseIn (𝒯.bag x) (a k) → cl (a k) \ Q = ∅ := by
    rintro k ⟨hv, hm⟩
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro col hcol
    apply Finset.subset_union_right (s₁ := Q' ∪ Q'')
    exact mem_colSet _ _ _ hm col hcol
  have hrun : ∀ z, z ∈ 𝒯.children x → ∀ Qz : Finset C, Qz ⊆ Q → Covers G cl 𝒯 Qz z →
      ∀ r e, IsRun (M z) r e → e < π.support.length → Zc G cl Q (a r) (a e) := by
    intro z hz Qz hQz hcovz r e hR he
    obtain ⟨hre, hall, hleft, hright⟩ := hR
    have hseg' : 𝒯.IsSegment baseIn π.support z ⟨r, by omega⟩ ⟨e, he⟩ := by
      refine ⟨Fin.mk_le_mk.2 hre, fun k h1 h2 => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨_, hk⟩ := hall k.val h1 h2
        exact hk
      · intro hm
        have hk' : k.val + 1 = r := by simpa using hk
        rcases hleft with h0 | h0
        · omega
        · apply h0
          have : k.val = r - 1 := by omega
          refine ⟨by omega, ?_⟩
          convert hm using 3
          omega
      · intro hm
        apply hright
        have hk' : k.val = e + 1 := by simpa using hk
        refine ⟨by have := k.2; omega, ?_⟩
        convert hm using 3
        omega
    have := Zc_of_cdist (hcovz.2 _ _ hseg')
    rw [ha, ha] at this
    exact Zc_mono hQz this
  have hseg0 := hseg
  obtain ⟨hij, hin, hl1, hr1⟩ := hseg
  have key := chain_main a (fun v => cl v \ Q = ∅) (Zc G cl Q) (fun _ _ _ h1 h2 => Zc_trans h1 h2)
    (fun _ _ h => Zc_symm h) (fun _ _ h => Zc_F h) (fun u hu => ⟨SimpleGraph.Walk.nil,
      fun v hv => by simp at hv; subst hv; exact hu⟩)
    (M x') (M x'') (fun k => baseIn (𝒯.bag x) (a k)) i.val j.val π.support.length (Fin.le_def.1 hij)
    (hMN x') (hMN x'')
    (fun k h1 h2 => by
      have hk : k < π.support.length := by have := j.2; omega
      have hm := hin ⟨k, hk⟩ (Fin.le_def.2 h1) (Fin.le_def.2 h2)
      rcases F1 _ hm with h | h | h
      · exact Or.inl (by rw [← ha k hk]; exact h)
      · exact Or.inr (Or.inl ⟨hk, h⟩)
      · exact Or.inr (Or.inr ⟨hk, h⟩))
    (fun k _ _ h1 h2 => by
      obtain ⟨hk, h1⟩ := h1
      obtain ⟨_, h2⟩ := h2
      rw [← ha k hk]; exact F2 _ h1 h2)
    (fun k _ _ h => hBF k h)
    (fun r e hR _ he => hrun x' hx' Q' (by rw [hQdef]; intro y hy; simp [hy]) hcov' r e hR
      (by have := j.2; omega))
    (fun r e hR _ he => hrun x'' hx'' Q'' (by rw [hQdef]; intro y hy; simp [hy]) hcov'' r e hR
      (by have := j.2; omega))
    (fun hi0 ⟨hk, hm⟩ => hl1 ⟨i.val - 1, hk⟩ (by simp; omega) (F3 x' _ hx' hm))
    (fun hi0 ⟨hk, hm⟩ => hl1 ⟨i.val - 1, hk⟩ (by simp; omega) (F3 x'' _ hx'' hm))
    (fun ⟨hk, hm⟩ => hr1 ⟨j.val + 1, hk⟩ rfl (F3 x' _ hx' hm))
    (fun ⟨hk, hm⟩ => hr1 ⟨j.val + 1, hk⟩ rfl (F3 x'' _ hx'' hm))
    (fun k h1 h2 hF1 hF2 => by
      have hk : k < π.length := by
        have h1 : π.support.length = π.length + 1 := π.length_support
        have := j.2; omega
      have hadj : G.Adj (a k) (a (k + 1)) := by
        have e1 : a k = π.getVert k := by
          simp only [a]
          rw [List.getD_eq_getElem _ _ (by rw [SimpleGraph.Walk.length_support]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert]
        have e2 : a (k + 1) = π.getVert (k + 1) := by
          simp only [a]
          rw [List.getD_eq_getElem _ _ (by rw [SimpleGraph.Walk.length_support]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert]
        rw [e1, e2]; exact π.adj_getVert_succ hk
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun u hu => ?_⟩
      simp at hu
      rcases hu with rfl | rfl
      · exact hF1
      · exact hF2)
  rw [ha, ha]
  exact cdist_zero_of key

#print axioms solution
