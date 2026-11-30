-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.subset_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:36:49.013935+00:00
-- url     : https://prove2.me/submissions/d283be2b-bb81-4d74-9258-b6040690f4f4

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_f3.hex_c9.Thm_MSTCuts2027_Parallel_Impl_prune_edges_spec
import Theorems.hex_c9.hex_3e.Thm_MSTCuts2027_Parallel_Impl_merge_queries_spec
import Theorems.hex_2e.hex_b9.Thm_MSTCuts2027_Parallel_Impl_assign_spec

open MSTCuts2027.Parallel Prog

namespace SubsetSpecAux

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Generic helpers -/

theorem mem_blockSet {n lo hi : ℕ} (h : lo ≤ hi) (v : Fin n) :
    v ∈ blockSet n lo hi ↔ lo ≤ (v : ℕ) ∧ (v : ℕ) < hi := by
  unfold blockSet
  rw [List.mem_toFinset, mem_blockList]
  omega

theorem treeUpTo_congr' {n : ℕ} {mem mem' : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) (hL : L.Nodup)
    (hl : l + L.length ≤ n)
    (hag : ∀ a, (Loc.word a ∈ treeCells n x l ∨ Loc.word a ∈ tableCells n L.toFinset L.toFinset ∨
      Loc.word a ∈ ptrCells n mem L.toFinset) → mem' a = mem a) :
    TreeUpTo mem' x l L J := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hs
  · have hJ0 : J = 0 := by rw [h0] at hJ; simpa using hJ
    subst hJ0
    refine ⟨fun i hi => by rw [h0] at hi; omega, fun j hj => by omega⟩
  have hn : 1 ≤ n := by omega
  have hJn : J < n := lt_of_le_of_lt hJ (clog_lt_of_le (by omega) hn)
  have hsz : ∀ j, roundSize L.length j ≤ n := fun j => le_trans (roundSize_le_self _ j) (by omega)
  have htree : ∀ j i, j < n → i < n → mem' (treeAddr n x l j i) = mem (treeAddr n x l j i) :=
    fun j i hj hi => hag _ (Or.inl ⟨j, hj, i, hi, rfl⟩)
  refine ⟨fun i hi => by rw [htree 0 i (by omega) (by omega)]; exact h.1 i hi, fun j hj => ?_⟩
  obtain ⟨hpair, hodd⟩ := h.2 j hj
  refine ⟨fun i hi => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨u, v, p, hu, hv, hp, hw⟩ := hpair i hi
    have hszj := hsz j
    have hszj1 := hsz (j + 1)
    have hrs : roundSize L.length (j + 1) = (roundSize L.length j + 1) / 2 := rfl
    have hne : u ≠ v := by
      intro huv
      have := tree_entries_ne h hJ hL (j := j) (i := 2 * i) (i' := 2 * i + 1) (by omega)
        (by omega) hi (by omega)
      rw [hu, hv, huv] at this; exact this rfl
    have hu' := u.2; have hv' := v.2
    obtain ⟨u0, hu0, hu0e⟩ := tree_entry_mem h hJ (j := j) (i := 2 * i) (by omega) (by omega)
    obtain ⟨v0, hv0, hv0e⟩ := tree_entry_mem h hJ (j := j) (i := 2 * i + 1) (by omega) hi
    have hu0u : u0 = u := Fin.ext (by rw [hu] at hu0e; exact_mod_cast hu0e.symm)
    have hv0v : v0 = v := Fin.ext (by rw [hv] at hv0e; exact_mod_cast hv0e.symm)
    subst hu0u hv0v
    have hu0' : u0 ∈ L.toFinset := List.mem_toFinset.2 hu0
    have hv0' : v0 ∈ L.toFinset := List.mem_toFinset.2 hv0
    have hpt : (mem (tableAddr n u0 v0)).toNat = p := by rw [hp]; simp
    refine ⟨u0, v0, p, ?_, ?_, ?_, ?_⟩
    · rw [htree j (2 * i) (by omega) (by omega)]; exact hu
    · rw [htree j (2 * i + 1) (by omega) (by omega)]; exact hv
    · rw [hag _ (Or.inr (Or.inl ⟨u0, hu0', v0, hv0', rfl⟩))]; exact hp
    · rw [htree (j + 1) i (by omega) (by omega), hw]
      unfold survivor
      rw [hag (p + x) (Or.inr (Or.inr ⟨u0, hu0', v0, hv0', hne, x, x.2, by rw [hpt]⟩)),
        hag (p + u0) (Or.inr (Or.inr ⟨u0, hu0', v0, hv0', hne, u0, u0.2, by rw [hpt]⟩))]
  · rw [htree (j + 1) _ (by omega) (by have := hsz j; omega),
      htree j _ (by omega) (by have := hsz j; omega)]
    exact hodd h1 h2

theorem isRecursionTree_congr {n : ℕ} {mem mem' : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)}
    (h : IsRecursionTree mem x l L) (hL : L.Nodup) (hl : l + L.length ≤ n)
    (hag : ∀ a, (Loc.word a ∈ treeCells n x l ∨ Loc.word a ∈ tableCells n L.toFinset L.toFinset ∨
      Loc.word a ∈ ptrCells n mem L.toFinset) → mem' a = mem a) :
    IsRecursionTree mem' x l L :=
  treeUpTo_congr' h le_rfl hL hl hag

theorem goodCells_word {n : ℕ} {T : Finset (Fin n)} {a : ℕ} (h : Loc.word a ∈ goodCells n T) :
    (1 ≤ a ∧ a < 1 + n * n) ∨ (cutBase n ≤ a ∧ a < roundsBase n) := by
  rcases h with (⟨u, hu, v, hv, he⟩ | ⟨u, hu, v, hv, he⟩) | ⟨y, hy, z, hz, w, hw, he⟩
  · cases he; exact Or.inl ⟨one_le_tableAddr _ _, tableAddr_lt u.2 v.2⟩
  · cases he
  · cases he; exact Or.inr ⟨cutAddr_ge _ _ _, cutAddr_lt y.2 z.2 hw⟩

theorem goodCells_real {n : ℕ} {T : Finset (Fin n)} {a : ℕ} (h : Loc.real a ∈ goodCells n T) :
    ∃ u ∈ T, ∃ v ∈ T, a = lamAddr n u v := by
  rcases h with (⟨u, hu, v, hv, he⟩ | ⟨u, hu, v, hv, he⟩) | ⟨y, hy, z, hz, w, hw, he⟩
  · cases he
  · cases he; exact ⟨u, hu, v, hv, rfl⟩
  · cases he

theorem agreeOn_of_halts {n : ℕ} {P : Oracle ℝ n} {f : ℕ} {args : List ℤ} {σ : Store ℝ}
    {o : Outcome ℝ} (h : Halts (machine P) algorithms f args σ o) {X : Set Loc}
    (hX : ∀ ℓ ∈ X, ℓ ∉ o.writes) : AgreeOn σ o.store X :=
  fun a => ⟨fun ha => h.frame_mem (hX _ ha), fun ha => h.frame_rmem (hX _ ha)⟩

theorem ptr_of_good {n : ℕ} {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {L : List (Fin n)}
    (h : Good F σ L.toFinset) :
    ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n := by
  intro u hu v hv huv
  obtain ⟨y, -, z, -, h1, -⟩ := h u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv) huv
  exact ⟨_, h1, cutAddr_ge y z 0, cutAddr_add_le y.2 z.2⟩

theorem ptrCells_owned {n : ℕ} {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {T : Finset (Fin n)}
    (h : Good F σ T) {ℓ : Loc} (hℓ : ℓ ∈ ptrCells n σ.mem T) : ℓ ∈ Owned n T := by
  obtain ⟨u, hu, v, hv, huv, w, hw, rfl⟩ := hℓ
  obtain ⟨y, hy, z, hz, h1, -⟩ := h u hu v hv huv
  rw [h1]; simp only [Int.toNat_natCast]
  exact ⟨y, hy, locOwner_cut y.2 z.2 hw⟩

theorem ptrCells_cut {n : ℕ} {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {T : Finset (Fin n)}
    (h : Good F σ T) {a : ℕ} (hℓ : Loc.word a ∈ ptrCells n σ.mem T) :
    ∃ y ∈ T, ∃ z ∈ T, Loc.word a ∈ slotCells n y z := by
  obtain ⟨u, hu, v, hv, huv, w, hw, he⟩ := hℓ
  obtain ⟨y, hy, z, hz, h1, -⟩ := h u hu v hv huv
  rw [h1] at he; simp only [Int.toNat_natCast] at he
  exact ⟨y, hy, z, hz, w, hw, he⟩

/-! ## Footprint separation -/

theorem pair_not_goodCells {n : ℕ} {T : Finset (Fin n)} {x a : Fin n} (h : ¬ (x ∈ T ∧ a ∈ T))
    {ℓ : Loc} (hℓ : ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨
      ℓ = Loc.word (tableAddr n a x) ∨ ℓ = Loc.real (lamAddr n x a) ∨
      ℓ = Loc.real (lamAddr n a x)) : ℓ ∉ goodCells n T := by
  have hx := x.2; have ha := a.2
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
  rintro ((⟨u, hu, v, hv, he⟩ | ⟨u, hu, v, hv, he⟩) | ⟨y, hy, z, hz, w, hw, he⟩) <;>
    rcases hℓ with ⟨w', hw', rfl⟩ | rfl | rfl | rfl | rfl <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at he
  · have := cutAddr_ge (n := n) x a w'; have := tableAddr_lt u.2 v.2; omega
  · obtain ⟨h1, h2⟩ := tableAddr_inj a.2 v.2 he
    have e1 : x = u := Fin.ext h1; have e2 : a = v := Fin.ext h2; subst e1 e2; exact h ⟨hu, hv⟩
  · obtain ⟨h1, h2⟩ := tableAddr_inj x.2 v.2 he
    have e1 : a = u := Fin.ext h1; have e2 : x = v := Fin.ext h2; subst e1 e2; exact h ⟨hv, hu⟩
  · obtain ⟨h1, h2⟩ := lamAddr_inj a.2 v.2 he
    have e1 : x = u := Fin.ext h1; have e2 : a = v := Fin.ext h2; subst e1 e2; exact h ⟨hu, hv⟩
  · obtain ⟨h1, h2⟩ := lamAddr_inj x.2 v.2 he
    have e1 : a = u := Fin.ext h1; have e2 : x = v := Fin.ext h2; subst e1 e2; exact h ⟨hv, hu⟩
  · obtain ⟨h1, h2, -⟩ := cutAddr_inj a.2 hw' z.2 hw he
    have e1 : x = y := Fin.ext h1; have e2 : a = z := Fin.ext h2; subst e1 e2; exact h ⟨hy, hz⟩
  · have := cutAddr_ge (n := n) y z w; have := tableAddr_lt x.2 a.2; omega
  · have := cutAddr_ge (n := n) y z w; have := tableAddr_lt a.2 x.2; omega

theorem range_not_goodCells {n : ℕ} {T : Finset (Fin n)} {b : ℕ}
    (h : (1 + n * n ≤ b ∧ b < cutBase n) ∨ roundsBase n ≤ b) : Loc.word b ∉ goodCells n T := by
  intro hg
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
  have := cutBase_le_roundsBase (n := n)
  rcases goodCells_word hg with h1 | h1 <;> omega

theorem tree_not_goodCells {n : ℕ} {T : Finset (Fin n)} {x l j i : ℕ} (hx : x < n) (hl : l < n)
    (hj : j < n) (hi : i < n) : Loc.word (treeAddr n x l j i) ∉ goodCells n T := by
  apply range_not_goodCells
  have := treeAddr_ge (n := n) x l j i; have := treeAddr_lt hx hl hj hi
  have := table_lt_treeBase (n := n)
  omega

theorem rounds_not_goodCells {n : ℕ} {T : Finset (Fin n)} {x l : ℕ} :
    Loc.word (roundsAddr n x l) ∉ goodCells n T :=
  range_not_goodCells (Or.inr (roundsAddr_ge x l))

theorem pair_not_treeCells {n : ℕ} {x a : Fin n} {x' l : ℕ} (hx' : x' < n) (hl : l < n)
    {ℓ : Loc} (hℓ : ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨
      ℓ = Loc.word (tableAddr n a x) ∨ ℓ = Loc.real (lamAddr n x a) ∨
      ℓ = Loc.real (lamAddr n a x)) : ℓ ∉ treeCells n x' l := by
  have := table_lt_treeBase (n := n)
  rintro ⟨j, hj, i, hi, he⟩
  have h1 := treeAddr_ge (n := n) x' l j i
  rcases hℓ with ⟨w', hw', rfl⟩ | rfl | rfl | rfl | rfl <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at he
  · have := treeAddr_lt hx' hl hj hi; have := cutAddr_ge (n := n) x a w'; omega
  · have := tableAddr_lt x.2 a.2; omega
  · have := tableAddr_lt a.2 x.2; omega

/-! ## Machine helpers -/

theorem le_wordMax {n : ℕ} (P : Oracle ℝ n) {k : ℕ} (hk : k ≤ n + 2) : k ≤ (machine P).wordMax := by
  show k ≤ (n + 2) ^ 6
  calc k ≤ n + 2 := hk
    _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _

theorem ready_idOrd_of_halts {n : ℕ} {P : Oracle ℝ n} {f : ℕ} {args : List ℤ} {σ : Store ℝ}
    {o : Outcome ℝ} {T : Finset (Fin n)} (hσ : IsReady n σ) (hid : IdOrd (n := n) σ)
    (h : Halts (machine P) algorithms f args σ o) (hw : ∀ ℓ ∈ o.writes, ℓ ∈ Owned n T) :
    IsReady n o.store ∧ IdOrd (n := n) o.store := by
  have hsh : ∀ ℓ ∈ SharedLoc n, ℓ ∉ o.writes := fun ℓ hℓ hw' =>
    not_owned_of_shared hℓ (hw ℓ hw')
  refine ⟨isReady_of_halts hσ h (hsh _ (Or.inl rfl)), fun i hi => ?_⟩
  rw [h.frame_mem (hsh _ (Or.inr ⟨i, hi, rfl⟩))]; exact hid i hi

theorem runs_ite_call {n : ℕ} {M : Machine ℝ n} {P : Program} {σ : Store ℝ} {vars : ℕ → ℤ}
    {c : Expr} {x : ℤ} {s t : Stmt} {f : ℕ} {args : List Expr} {xs : List ℤ} {o : Outcome ℝ}
    (hc : EvalTo M σ vars c x ∅) (hst : (if x ≠ 0 then s else t) = .call f args)
    (ha : EvalListTo M σ vars args xs ∅) (h : Halts M P f xs σ o) :
    ∃ g, Runs M P (.ite c s t) σ vars g ∧ g.store = o.store ∧ g.writes = o.writes ∧
      g.reads ⊆ o.reads ∧ g.work = o.work + 2 ∧ g.depth = o.depth + 2 := by
  have hs : Spec M P (.ite c s t) σ vars (fun g => g.store = o.store ∧ g.writes = o.writes ∧
      g.reads ⊆ o.reads ∧ g.work = o.work + 2 ∧ g.depth = o.depth + 2) := by
    apply spec_ite hc
    rw [hst]
    apply spec_call_halts ha ⟨o, h, rfl⟩
    rintro _ rfl r hr r' hr'
    rw [Finset.subset_empty.1 hr, Finset.subset_empty.1 hr']
    simp
  obtain ⟨g, hg, hq⟩ := hs
  exact ⟨g, hg, hq⟩

theorem spec_parFor2 {n : ℕ} {M : Machine ℝ n} {P : Program} {σ : Store ℝ} {vars : ℕ → ℤ}
    {S : Finset Loc} {Q : Outcome ℝ → Prop} {i : ℕ} {lo hi : Expr} {body : Stmt}
    (hlo : EvalTo M σ vars lo ((0 : ℕ) : ℤ) S) (hhi : EvalTo M σ vars hi ((2 : ℕ) : ℤ) S)
    (g0 g1 : Outcome ℝ) (h0 : Runs M P body σ (Function.update vars i 0) g0)
    (h1 : Runs M P body σ (Function.update vars i 1) g1) (hc : Compatible g0 g1)
    (h : ∀ r ⊆ S, Q (parOutcome σ vars r [g0, g1])) :
    Spec M P (.parFor i lo hi body) σ vars Q := by
  have e2 : (((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).toNat = 2 := by rfl
  have hl : (List.range 2).map (fun k => if k = 0 then g0 else g1) = [g0, g1] := by
    simp [List.range_succ]
  apply spec_parFor hlo hhi (fun k => if k = 0 then g0 else g1)
  · rw [e2]; intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa using h0
    · simpa using h1
  · rw [e2, hl]; simpa using hc
  · rw [e2, hl]; exact h

theorem par2_agree {σ : Store ℝ} {g g' : Outcome ℝ} {gs : List (Outcome ℝ)} {X : Set Loc}
    (hgs : gs = [g, g'] ∨ gs = [g', g]) (hd : Disjoint g.writes g'.writes)
    (hX : ∀ ℓ ∈ X, ℓ ∉ g'.writes)
    (hfm : ∀ a, Loc.word a ∉ g.writes → g.store.mem a = σ.mem a)
    (hfr : ∀ a, Loc.real a ∉ g.writes → g.store.rmem a = σ.rmem a) :
    AgreeOn g.store (parStore σ gs) X := by
  have hpw : gs.Pairwise (fun o o' => Disjoint o.writes o'.writes) := by
    rcases hgs with rfl | rfl <;> simp [hd, hd.symm]
  have hmem : g ∈ gs := by rcases hgs with rfl | rfl <;> simp
  have hall : ∀ ℓ, ℓ ∉ g.writes → ℓ ∉ g'.writes → ∀ o ∈ gs, ℓ ∉ o.writes := by
    intro ℓ h1 h2 o ho
    rcases hgs with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl <;> assumption
  intro a
  constructor
  · intro ha
    by_cases hw : Loc.word a ∈ g.writes
    · exact parStore_mem_of a gs σ hpw g hmem hw
    · rw [parStore_mem_not a gs σ (hall _ hw (hX _ ha)), hfm a hw]
  · intro ha
    by_cases hw : Loc.real a ∈ g.writes
    · exact parStore_rmem_of a gs σ hpw g hmem hw
    · rw [parStore_rmem_not a gs σ (hall _ hw (hX _ ha)), hfr a hw]

/-! ## Base case `hi - lo ≤ 1` -/

theorem case_small {n : ℕ} {F : Finset (Fin n) → ℝ} {P : Oracle ℝ n} {σ : Store ℝ} {lo hi : ℕ}
    (hle : lo ≤ hi) (h1 : hi - lo ≤ 1) (hhi : hi ≤ n) :
    ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), (hi : ℤ)] σ o ∧
      Good F o.store (blockSet n lo hi) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo hi)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo hi) ∨ ℓ ∈ SharedLoc n) ∧
      o.work ≤ 3 ∧ o.depth ≤ 3 := by
  have hW := le_wordMax P (k := n) (by omega)
  have hW2 := le_wordMax P (k := 2) (by omega)
  have ev : ∀ {σ' : Store ℝ} {S : Finset Loc} (vars : ℕ → ℤ) (i k : ℕ), vars i = (k : ℤ) →
      k ≤ n → EvalTo (machine P) σ' vars (.var i) (k : ℤ) S :=
    fun vars i k h hk => evalTo_natVar h (le_trans hk hW)
  apply spec_of_halts (body := subsetBody) rfl
  simp only [subsetBody, block]
  apply spec_seq
  apply spec_setVar (S := ∅) (evalTo_natSub (ev (frame [(lo : ℤ), (hi : ℤ)]) 1 hi rfl hhi)
    (ev (frame [(lo : ℤ), (hi : ℤ)]) 0 lo rfl (by omega)) hle (by omega))
  intro r hr
  apply spec_ite (S := ∅) (evalTo_le (ev _ 2 (hi - lo) (by simp) (by omega))
    (evalTo_natConst 1 (by omega)))
  rw [if_pos (by simp; omega)]
  apply spec_skip
  intro r' hr'
  rw [Finset.subset_empty.1 hr, Finset.subset_empty.1 hr']
  refine ⟨fun u hu v hv huv => ?_, by simp, by simp, by simp, by simp⟩
  rw [mem_blockSet hle] at hu hv
  exact absurd (Fin.ext (by omega)) huv

/-! ## Base case `hi - lo = 2` -/

theorem case_two {n : ℕ} {F : Finset (Fin n) → ℝ} {P : Oracle ℝ n} {DP WP : ℕ}
    (hP : IsMincutOracle F P) (hB : ∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP)
    {σ : Store ℝ} {lo : ℕ} (hσ : IsReady n σ) (hid : IdOrd (n := n) σ) (hhi : lo + 2 ≤ n) :
    ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), ((lo + 2 : ℕ) : ℤ)] σ o ∧
      Good F o.store (blockSet n lo (lo + 2)) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo (lo + 2))) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo (lo + 2)) ∨ ℓ ∈ SharedLoc n) ∧
      o.work ≤ WP + 9 ∧ o.depth ≤ DP + 9 := by
  have hW := le_wordMax P (k := n) (by omega)
  have hW2 := le_wordMax P (k := 2) (by omega)
  have hWn : (n + 2) ^ 6 ≤ (machine P).wordMax := le_rfl
  have bW : ∀ t, t ≤ 9 * (n + 1) ^ 4 → t ≤ (machine P).wordMax := fun t ht => pow6_bound ht
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have ev : ∀ {σ' : Store ℝ} {S : Finset Loc} (vars : ℕ → ℤ) (i k : ℕ), vars i = (k : ℤ) →
      k ≤ n → EvalTo (machine P) σ' vars (.var i) (k : ℤ) S :=
    fun vars i k h hk => evalTo_natVar h (le_trans hk hW)
  set a : Fin n := ⟨lo, by omega⟩ with ha_def
  set b : Fin n := ⟨lo + 1, by omega⟩ with hb_def
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  set S2 : Finset Loc := {Loc.word 0, Loc.word (ordAddr n lo), Loc.word (ordAddr n (lo + 1)),
    Loc.real (lamAddr n lo (lo + 1))} with hS2
  have hS0 : Loc.word 0 ∈ S2 := by simp [S2]
  have hcb1 : 1 ≤ cutBase n := by unfold cutBase treeBase; omega
  apply spec_of_halts (body := subsetBody) rfl
  simp only [subsetBody, block]
  apply spec_seq
  apply spec_setVar (S := ∅) (evalTo_natSub (ev (frame [(lo : ℤ), ((lo + 2 : ℕ) : ℤ)]) 1 (lo + 2)
    rfl hhi) (ev (frame [(lo : ℤ), ((lo + 2 : ℕ) : ℤ)]) 0 lo rfl (by omega)) (by omega) (by omega))
  intro r hr
  apply spec_ite (S := ∅) (evalTo_le (ev _ 2 (lo + 2 - lo) (by simp) (by omega))
    (evalTo_natConst 1 (by omega)))
  rw [if_neg (by simp)]
  apply spec_ite (S := ∅) (evalTo_eq (ev _ 2 (lo + 2 - lo) (by simp) (by omega))
    (evalTo_natConst 2 hW2))
  rw [if_pos (by simp)]
  apply spec_seq
  apply spec_setVar (S := S2) (evalTo_natRead (evalTo_eOrd hσ.1 hS0 hWn
    (ev _ 0 lo (by simp [frame]) (by omega)) (by omega)) (bW _ (by unfold ordAddr; nlinarith [hq]))
    (by simp [S2]) (hid lo (by omega)) (by omega))
  intro r1 hr1
  apply spec_seq
  apply spec_setVar (S := S2) (evalTo_natRead (evalTo_eOrd hσ.1 hS0 hWn
    (evalTo_natAdd (ev _ 0 lo (by simp [frame]) (by omega)) (evalTo_natConst 1 (by omega))
      (by omega)) (by omega)) (bW _ (by unfold ordAddr; nlinarith [hq]))
    (by simp [S2]) (hid (lo + 1) (by omega)) (by omega))
  intro r2 hr2
  dsimp only
  have hkd : cutAddr n lo (lo + 1) + n ≤ (machine P).wordMax :=
    le_trans (cutAddr_add_le (by omega) (by omega))
      (bW _ (by unfold roundsBase cutBase treeBase; nlinarith [hq]))
  have hke : lamAddr n lo (lo + 1) ≤ (machine P).wordMax :=
    bW _ (by have := lamAddr_lt (n := n) (u := lo) (v := lo + 1) (by omega) (by omega); nlinarith [hq])
  have hke' : lamAddr n (lo + 1) lo ≤ (machine P).wordMax :=
    bW _ (by have := lamAddr_lt (n := n) (u := lo + 1) (v := lo) (by omega) (by omega); nlinarith [hq])
  have ht1 : tableAddr n lo (lo + 1) ≤ (machine P).wordMax :=
    bW _ (by have := tableAddr_lt (n := n) (u := lo) (v := lo + 1) (by omega) (by omega); nlinarith [hq])
  have ht2 : tableAddr n (lo + 1) lo ≤ (machine P).wordMax :=
    bW _ (by have := tableAddr_lt (n := n) (u := lo + 1) (v := lo) (by omega) (by omega); nlinarith [hq])
  have hkd0 : 0 < cutAddr n lo (lo + 1) := by have := cutAddr_ge (n := n) lo (lo + 1) 0; omega
  have h0a : (storeAnswer σ ((machine P).oracle a b) (cutAddr n lo (lo + 1))
      (lamAddr n lo (lo + 1))).mem 0 = n := by
    simp only [storeAnswer]; rw [dif_neg (by omega)]; exact hσ.1
  apply spec_seq
  apply spec_oracle (S := S2) (a := a) (b := b) (kd := cutAddr n lo (lo + 1))
    (ke := lamAddr n lo (lo + 1))
    (show EvalTo _ _ _ _ ((a : ℕ) : ℤ) _ from ev _ 3 lo (by simp) (by omega))
    (show EvalTo _ _ _ _ ((b : ℕ) : ℤ) _ from ev _ 4 (lo + 1) (by simp) (by omega))
    (evalTo_eCut hσ.1 hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega))
    (evalTo_eLam hσ.1 hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega)) hab hkd hke
  intro r3 hr3
  dsimp only
  apply spec_seq
  apply spec_write (S := S2) (evalTo_eTable h0a hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega)) ht1
    (evalTo_eCut h0a hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega))
  intro r4 hr4
  dsimp only
  have h0b : (Function.update (storeAnswer σ ((machine P).oracle a b) (cutAddr n lo (lo + 1))
      (lamAddr n lo (lo + 1))).mem (tableAddr n lo (lo + 1)) (cutAddr n lo (lo + 1) : ℤ)) 0 = n := by
    rw [Function.update_of_ne (by have := one_le_tableAddr (n := n) lo (lo + 1); omega)]; exact h0a
  apply spec_seq
  refine spec_write (S := S2) (evalTo_eTable ?_ hS0 hWn (ev _ 4 (lo + 1) (by simp) (by omega))
      (ev _ 3 lo (by simp) (by omega)) (by omega) (by omega)) ht2
    (evalTo_eCut ?_ hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega)) ?_
  · exact h0b
  · exact h0b
  intro r5 hr5
  dsimp only
  have h0c : (Function.update (Function.update (storeAnswer σ ((machine P).oracle a b)
      (cutAddr n lo (lo + 1)) (lamAddr n lo (lo + 1))).mem (tableAddr n lo (lo + 1))
      (cutAddr n lo (lo + 1) : ℤ)) (tableAddr n (lo + 1) lo) (cutAddr n lo (lo + 1) : ℤ)) 0 = n := by
    rw [Function.update_of_ne (by have := one_le_tableAddr (n := n) (lo + 1) lo; omega)]; exact h0b
  refine spec_rcopy (S := S2) (evalTo_eLam ?_ hS0 hWn (ev _ 4 (lo + 1) (by simp) (by omega))
      (ev _ 3 lo (by simp) (by omega)) (by omega) (by omega))
    (evalTo_eLam ?_ hS0 hWn (ev _ 3 lo (by simp) (by omega))
      (ev _ 4 (lo + 1) (by simp) (by omega)) (by omega) (by omega)) hke' hke (by simp [S2]) ?_
  · exact h0c
  · exact h0c
  intro r6 hr6
  dsimp only
  intro r7 hr7 r8 hr8
  rw [Finset.subset_empty.1 hr, Finset.subset_empty.1 hr7, Finset.subset_empty.1 hr8]
  have hmab : (machine P).oracle a b = P a b := rfl
  rw [hmab]
  obtain ⟨hmc, hval⟩ := hP a b hab
  have hBab := hB a b hab
  have haS : a ∈ blockSet n lo (lo + 2) := by rw [mem_blockSet (by omega)]; simp [a]
  have hbS : b ∈ blockSet n lo (lo + 2) := by rw [mem_blockSet (by omega)]; simp [b]
  have hSab : ∀ v ∈ blockSet n lo (lo + 2), v = a ∨ v = b := by
    intro v hv; rw [mem_blockSet (by omega)] at hv
    rcases (show (v : ℕ) = lo ∨ (v : ℕ) = lo + 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have ht12 : tableAddr n lo (lo + 1) ≠ tableAddr n (lo + 1) lo := by
    intro h; have := tableAddr_inj (n := n) (by omega) (by omega) h; omega
  have hl12 : lamAddr n lo (lo + 1) ≠ lamAddr n (lo + 1) lo := by
    intro h; have := lamAddr_inj (n := n) (by omega) (by omega) h; omega
  have hcutw : ∀ w < n, cutAddr n lo (lo + 1) + w ≠ tableAddr n lo (lo + 1) ∧
      cutAddr n lo (lo + 1) + w ≠ tableAddr n (lo + 1) lo := by
    intro w hw
    have := cutAddr_ge (n := n) lo (lo + 1) w; have := table_lt_treeBase (n := n)
    have := treeBase_le_cutBase (n := n)
    have := tableAddr_lt (n := n) (u := lo) (v := lo + 1) (by omega) (by omega)
    have := tableAddr_lt (n := n) (u := lo + 1) (v := lo) (by omega) (by omega)
    omega
  set σa := storeAnswer σ (P a b) (cutAddr n lo (lo + 1)) (lamAddr n lo (lo + 1)) with hσa
  have hgood : GoodEntry F { mem := Function.update (Function.update σa.mem (tableAddr n lo (lo + 1)) ((cutAddr n lo (lo + 1) : ℕ) : ℤ)) (tableAddr n (lo + 1) lo) ((cutAddr n lo (lo + 1) : ℕ) : ℤ), rmem := Function.update σa.rmem (lamAddr n (lo + 1) lo) (σa.rmem (lamAddr n lo (lo + 1))) } (blockSet n lo (lo + 2)) a b := by
    refine ⟨a, haS, b, hbS, ?_, ?_, ?_, ?_, ?_⟩
    · show Function.update (Function.update _ _ _) _ _ (tableAddr n lo (lo + 1)) = _
      rw [Function.update_of_ne ht12, Function.update_self]
    · show Function.update _ _ _ (tableAddr n (lo + 1) lo) = _
      rw [Function.update_self]
    · have hc : cutAt n (Function.update (Function.update σa.mem (tableAddr n lo (lo + 1)) ((cutAddr n lo (lo + 1) : ℕ) : ℤ)) (tableAddr n (lo + 1) lo) ((cutAddr n lo (lo + 1) : ℕ) : ℤ)) (cutAddr n a b) = (P a b).cut := by
        ext w
        rw [mem_cutAt]
        show Function.update (Function.update _ _ _) _ _ (cutAddr n lo (lo + 1) + w) ≠ 0 ↔ _
        rw [Function.update_of_ne (hcutw w w.2).2, Function.update_of_ne (hcutw w w.2).1]
        simp only [σa, storeAnswer]
        rw [dif_pos ⟨by omega, by omega⟩]
        have hw : (⟨cutAddr n lo (lo + 1) + ↑w - cutAddr n lo (lo + 1), by omega⟩ : Fin n) = w :=
          Fin.ext (by simp)
        rw [hw]
        split_ifs with h <;> simp [h]
      exact hc ▸ hmc
    · show Function.update _ _ _ (lamAddr n lo (lo + 1)) = _
      rw [Function.update_of_ne hl12]
      simp only [σa, storeAnswer, if_true]
      rw [hval, lam_eq_of_isMincut F hmc]
    · show Function.update _ _ _ (lamAddr n (lo + 1) lo) = _
      rw [Function.update_self]
      simp only [σa, storeAnswer, if_true]
      rw [hval, lam_eq_of_isMincut F hmc]
  have hS2ok : ∀ ℓ ∈ S2, ℓ ∈ Owned n (blockSet n lo (lo + 2)) ∨ ℓ ∈ SharedLoc n := by
    intro ℓ hℓ
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨lo, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨lo + 1, by omega, rfl⟩)
    · exact Or.inl ⟨a, haS, locOwner_lam (by omega) (by omega)⟩
  refine ⟨fun u hu v hv huv => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, by omega, by omega⟩
  · rcases hSab u hu with rfl | rfl <;> rcases hSab v hv with rfl | rfl
    · exact absurd rfl huv
    · exact hgood
    · exact hgood.symm
    · exact absurd rfl huv
  · simp only [Finset.mem_union, answerWrites, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range, Finset.mem_singleton, Finset.notMem_empty, false_or] at hℓ
    rcases hℓ with (rfl | ⟨w, hw, rfl⟩) | rfl | rfl | rfl
    · exact ⟨a, haS, locOwner_lam (by omega) (by omega)⟩
    · exact ⟨a, haS, locOwner_cut (by omega) (by omega) hw⟩
    · exact ⟨a, haS, locOwner_table (by omega) (by omega)⟩
    · exact ⟨b, hbS, locOwner_table (by omega) (by omega)⟩
    · exact ⟨b, hbS, locOwner_lam (by omega) (by omega)⟩
  · apply hS2ok
    simp only [Finset.mem_union, Finset.notMem_empty, false_or] at hℓ
    rcases hℓ with h | h | h | h | h | h
    · exact hr1 h
    · exact hr2 h
    · exact hr3 h
    · exact hr4 h
    · exact hr5 h
    · exact hr6 h

/-! ## The recursive step -/

theorem case_step {n : ℕ} {F : Finset (Fin n) → ℝ} {P : Oracle ℝ n} {DP WP c1 c2 c3 : ℕ}
    (hF : IsSymmetricCutFunction F) (hP : IsMincutOracle F P)
    (hB : ∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP)
    (hprune : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
      (∀ u ∈ LB, ∀ v ∈ LB, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
        cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
      ∃ o, Halts (machine P) algorithms Prog.pPruneEdges
          [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
        (∀ x ∈ LA, IsRecursionTree o.store.mem x lb LB ∧
          o.store.mem (roundsAddr n x lb) = (Nat.clog 2 LB.length : ℤ)) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨ ℓ = Loc.word (roundsAddr n x lb)) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
          ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨ ℓ ∈ ptrCells n σ.mem LB.toFinset) ∧
        o.work ≤ c1 * (LA.length * LB.length + 1) ∧ o.depth ≤ c1 * (Nat.clog 2 LB.length + 1))
    (hmerge : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → OrdOK σ la LA → Disjoint LA.toFinset LB.toFinset → lb < n →
      (∀ x ∈ LA, ∃ r < n, ∃ a ∈ LB, σ.mem (roundsAddr n x lb) = (r : ℤ) ∧
        σ.mem (treeAddr n x lb r 0) = ((a : ℕ) : ℤ)) →
      ∃ o, Halts (machine P) algorithms Prog.pMergeQueries [(la : ℤ), (LA.length : ℤ), (lb : ℤ)] σ o ∧
        (∀ x ∈ LA, ∀ a : Fin n, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) →
          GoodEntry F o.store {x, a} x a) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ∃ a ∈ LB, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) ∧
          (ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨ ℓ = Loc.word (tableAddr n a x) ∨
            ℓ = Loc.real (lamAddr n x a) ∨ ℓ = Loc.real (lamAddr n a x))) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨
          ℓ = Loc.word (roundsAddr n x lb) ∨ ∃ a ∈ LB, ℓ = Loc.real (lamAddr n x a)) ∧
        o.work ≤ LA.length * (WP + c2) + c2 ∧ o.depth ≤ DP + c2)
    (hassign : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
      Good F σ LB.toFinset →
      (∀ x ∈ LA, IsRecursionTree σ.mem x lb LB ∧
        ∀ a : Fin n, σ.mem (treeAddr n x lb (Nat.clog 2 LB.length) 0) = ((a : ℕ) : ℤ) →
          GoodEntry F σ (insert x LB.toFinset) x a) →
      ∃ o, Halts (machine P) algorithms Prog.pAssign
          [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
        (∀ x ∈ LA, ∀ y ∈ LB, GoodEntry F o.store (insert x LB.toFinset) x y) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ assignCells n x LB.toFinset) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
          ℓ ∈ tableCells n LA.toFinset LB.toFinset ∨ ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨
          ℓ ∈ lamCells n LA.toFinset LB.toFinset ∨ ℓ ∈ lamCells n LB.toFinset LB.toFinset) ∧
        o.work ≤ c3 * (LA.length * LB.length + 1) ∧ o.depth ≤ c3 * (Nat.clog 2 LB.length + 1))
    {σ : Store ℝ} {lo hi : ℕ} (hσ : IsReady n σ) (hid : IdOrd (n := n) σ) (h3 : lo + 3 ≤ hi)
    (hhi : hi ≤ n) {oA oB : Outcome ℝ}
    (hA : Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), ((lo + (hi - lo) / 2 : ℕ) : ℤ)] σ oA)
    (hAg : Good F oA.store (blockSet n lo (lo + (hi - lo) / 2)))
    (hAw : ∀ ℓ ∈ oA.writes, ℓ ∈ Owned n (blockSet n lo (lo + (hi - lo) / 2)))
    (hAr : ∀ ℓ ∈ oA.reads, ℓ ∈ Owned n (blockSet n lo (lo + (hi - lo) / 2)) ∨ ℓ ∈ SharedLoc n)
    (hB' : Halts (machine P) algorithms Prog.pSubset [((lo + (hi - lo) / 2 : ℕ) : ℤ), (hi : ℤ)] σ oB)
    (hBg : Good F oB.store (blockSet n (lo + (hi - lo) / 2) hi))
    (hBw : ∀ ℓ ∈ oB.writes, ℓ ∈ Owned n (blockSet n (lo + (hi - lo) / 2) hi))
    (hBr : ∀ ℓ ∈ oB.reads, ℓ ∈ Owned n (blockSet n (lo + (hi - lo) / 2) hi) ∨ ℓ ∈ SharedLoc n) :
    ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), (hi : ℤ)] σ o ∧
      Good F o.store (blockSet n lo hi) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo hi)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo hi) ∨ ℓ ∈ SharedLoc n) ∧
      o.work ≤ oA.work + oB.work + c1 * ((hi - lo) / 2 * (hi - (lo + (hi - lo) / 2)) + 1) +
        ((hi - lo) / 2 * (WP + c2) + c2) + c3 * ((hi - lo) / 2 * (hi - (lo + (hi - lo) / 2)) + 1) + 12 ∧
      o.depth ≤ max oA.depth oB.depth + c1 * (Nat.clog 2 (hi - (lo + (hi - lo) / 2)) + 1) +
        (DP + c2) + c3 * (Nat.clog 2 (hi - (lo + (hi - lo) / 2)) + 1) + 10 := by
  set mid := lo + (hi - lo) / 2 with hmid
  have hlm : lo + 1 ≤ mid := by omega
  have hmh : mid + 2 ≤ hi := by omega
  have hmn : mid < n := by omega
  set A := blockList n lo (mid - lo) with hAdef
  set B := blockList n mid (hi - mid) with hBdef
  have hAl : A.length = mid - lo := blockList_length (by omega)
  have hBl : B.length = hi - mid := blockList_length (by omega)
  have hBne : B ≠ [] := by intro h; rw [h] at hBl; simp at hBl; omega
  have hSA : blockSet n lo mid = A.toFinset := rfl
  have hSB : blockSet n mid hi = B.toFinset := rfl
  rw [hSA] at hAg hAw hAr
  rw [hSB] at hBg hBw hBr
  have memA : ∀ v : Fin n, v ∈ A.toFinset ↔ lo ≤ (v : ℕ) ∧ (v : ℕ) < mid := fun v => by
    rw [← hSA, mem_blockSet (by omega)]
  have memB : ∀ v : Fin n, v ∈ B.toFinset ↔ mid ≤ (v : ℕ) ∧ (v : ℕ) < hi := fun v => by
    rw [← hSB, mem_blockSet (by omega)]
  have memS : ∀ v : Fin n, v ∈ blockSet n lo hi ↔ lo ≤ (v : ℕ) ∧ (v : ℕ) < hi :=
    mem_blockSet (by omega)
  have hdisj : Disjoint A.toFinset B.toFinset := Finset.disjoint_left.2 fun v h1 h2 => by
    rw [memA] at h1; rw [memB] at h2; omega
  have hAS : A.toFinset ⊆ blockSet n lo hi := fun v h => by rw [memA] at h; rw [memS]; omega
  have hBS : B.toFinset ⊆ blockSet n lo hi := fun v h => by rw [memB] at h; rw [memS]; omega
  have hxA : ∀ x ∈ A, x ∉ B.toFinset := fun x hx hxB =>
    Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 hx) hxB
  have hxS : ∀ x ∈ A, x ∈ blockSet n lo hi := fun x hx => hAS (List.mem_toFinset.2 hx)
  have hyS : ∀ y ∈ B, y ∈ blockSet n lo hi := fun y hy => hBS (List.mem_toFinset.2 hy)
  have hOA : Owned n A.toFinset ⊆ Owned n (blockSet n lo hi) := owned_mono hAS
  have hOB : Owned n B.toFinset ⊆ Owned n (blockSet n lo hi) := owned_mono hBS
  have hW := le_wordMax P (k := n) (by omega)
  have hW2 := le_wordMax P (k := 2) (by omega)
  have ev : ∀ {σ' : Store ℝ} {S : Finset Loc} (vars : ℕ → ℤ) (i k : ℕ), vars i = (k : ℤ) →
      k ≤ n → EvalTo (machine P) σ' vars (.var i) (k : ℤ) S :=
    fun vars i k h hk => evalTo_natVar h (le_trans hk hW)
  set V3 : ℕ → ℤ := Function.update (Function.update (frame [(lo : ℤ), (hi : ℤ)]) 2
    ((hi - lo : ℕ) : ℤ)) 3 ((mid : ℕ) : ℤ) with hV3
  have v0 : V3 0 = (lo : ℤ) := by simp [V3, frame]
  have v1 : V3 1 = (hi : ℤ) := by simp [V3, frame]
  have v3 : V3 3 = (mid : ℤ) := by simp [V3]
  -- the two threads
  obtain ⟨gA, hgA, gAs, gAw, gAr, gAwk, gAd⟩ := runs_ite_call (M := machine P) (P := algorithms)
    (σ := σ) (vars := Function.update V3 4 0) (s := .call pSubset [.var 0, .var 3])
    (t := .call pSubset [.var 3, .var 1])
    (evalTo_eq (ev _ 4 0 (by simp) (by omega)) (evalTo_natConst 0 (by omega))) (by simp)
    (evalListTo_cons (ev _ 0 lo (by simp [V3, frame]) (by omega))
      (evalListTo_cons (ev _ 3 mid (by simp [V3]) (by omega)) evalListTo_nil)) hA
  obtain ⟨gB, hgB, gBs, gBw, gBr, gBwk, gBd⟩ := runs_ite_call (M := machine P) (P := algorithms)
    (σ := σ) (vars := Function.update V3 4 1) (s := .call pSubset [.var 0, .var 3])
    (t := .call pSubset [.var 3, .var 1])
    (evalTo_eq (ev _ 4 1 (by simp) (by omega)) (evalTo_natConst 0 (by omega))) (by simp)
    (evalListTo_cons (ev _ 3 mid (by simp [V3]) (by omega))
      (evalListTo_cons (ev _ 1 hi (by simp [V3, frame]) (by omega)) evalListTo_nil)) hB'
  have hcomp : Compatible gA gB := by
    refine ⟨Finset.disjoint_left.2 fun ℓ h1 h2 => ?_, Finset.disjoint_left.2 fun ℓ h1 h2 => ?_,
      Finset.disjoint_left.2 fun ℓ h1 h2 => ?_⟩
    · rw [gAw] at h1; rw [gBw] at h2; exact owned_disjoint hdisj (hAw ℓ h1) (hBw ℓ h2)
    · rw [gAw] at h1
      rcases hBr ℓ (gBr h2) with h | h
      · exact owned_disjoint hdisj (hAw ℓ h1) h
      · exact not_owned_of_shared h (hAw ℓ h1)
    · rw [gBw] at h2
      rcases hAr ℓ (gAr h1) with h | h
      · exact owned_disjoint hdisj h (hBw ℓ h2)
      · exact not_owned_of_shared h (hBw ℓ h2)
  -- the memory after the parallel recursive calls
  set σ1 := parStore σ [gA, gB] with hσ1
  have hfmA : ∀ a, Loc.word a ∉ gA.writes → gA.store.mem a = σ.mem a := fun a ha => by
    rw [gAs]; rw [gAw] at ha; exact hA.frame_mem ha
  have hfrA : ∀ a, Loc.real a ∉ gA.writes → gA.store.rmem a = σ.rmem a := fun a ha => by
    rw [gAs]; rw [gAw] at ha; exact hA.frame_rmem ha
  have hfmB : ∀ a, Loc.word a ∉ gB.writes → gB.store.mem a = σ.mem a := fun a ha => by
    rw [gBs]; rw [gBw] at ha; exact hB'.frame_mem ha
  have hfrB : ∀ a, Loc.real a ∉ gB.writes → gB.store.rmem a = σ.rmem a := fun a ha => by
    rw [gBs]; rw [gBw] at ha; exact hB'.frame_rmem ha
  have agA : AgreeOn oA.store σ1 (Owned n A.toFinset) := by
    rw [← gAs]
    exact par2_agree (Or.inl rfl) hcomp.1
      (fun ℓ hℓ hw => owned_disjoint hdisj hℓ (hBw ℓ (gBw ▸ hw))) hfmA hfrA
  have agB : AgreeOn oB.store σ1 (Owned n B.toFinset) := by
    rw [← gBs]
    exact par2_agree (Or.inr rfl) hcomp.1.symm
      (fun ℓ hℓ hw => owned_disjoint hdisj (hAw ℓ (gAw ▸ hw)) hℓ) hfmB hfrB
  have hsh1 : ∀ a, Loc.word a ∈ SharedLoc n → σ1.mem a = σ.mem a := by
    intro a ha
    apply parStore_mem_not
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [gAw]; exact fun hw => not_owned_of_shared ha (hAw _ hw)
    · rw [gBw]; exact fun hw => not_owned_of_shared ha (hBw _ hw)
  have hRA := isReady_of_halts hσ hA (fun hw => not_owned_of_shared (Or.inl rfl) (hAw _ hw))
  have hRB := isReady_of_halts hσ hB' (fun hw => not_owned_of_shared (Or.inl rfl) (hBw _ hw))
  have hR1 : IsReady n σ1 := by
    refine ⟨by rw [hsh1 0 (Or.inl rfl)]; exact hσ.1, fun a => ?_⟩
    rcases parStore_mem_cases a [gA, gB] σ with h | ⟨o, ho, h⟩
    · rw [h]; exact hσ.2 a
    · rw [h]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · rw [gAs]; exact hRA.2 a
      · rw [gBs]; exact hRB.2 a
  have hid1 : IdOrd (n := n) σ1 := fun i hi => by
    rw [hsh1 _ (Or.inr ⟨i, hi, rfl⟩)]; exact hid i hi
  have hG1A : Good F σ1 A.toFinset := hAg.transfer agA
  have hG1B : Good F σ1 B.toFinset := hBg.transfer agB
  -- pruning
  obtain ⟨oP, hPh, hPt, hPw, hPr, hPwk, hPd⟩ := hprune σ1 lo mid A B hR1 hBne
    (hid1.ordOK (by omega)) (hid1.ordOK (by omega)) hdisj (ptr_of_good hG1B)
  have hPwO : ∀ ℓ ∈ oP.writes, ℓ ∈ Owned n A.toFinset := by
    intro ℓ hℓ
    obtain ⟨x, hx, h⟩ := hPw ℓ hℓ
    rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl
    · exact ⟨x, List.mem_toFinset.2 hx, locOwner_tree x.2 hmn hj hi⟩
    · exact ⟨x, List.mem_toFinset.2 hx, locOwner_rounds x.2 hmn⟩
  have hPwG : ∀ T : Finset (Fin n), ∀ ℓ ∈ oP.writes, ℓ ∉ goodCells n T := by
    intro T ℓ hℓ
    obtain ⟨x, hx, h⟩ := hPw ℓ hℓ
    rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl
    · exact tree_not_goodCells x.2 hmn hj hi
    · exact rounds_not_goodCells
  obtain ⟨hR2, hid2⟩ := ready_idOrd_of_halts hR1 hid1 hPh hPwO
  have hG2A : Good F oP.store A.toFinset :=
    hG1A.transfer' (agreeOn_of_halts hPh fun ℓ hℓ hw => hPwG _ ℓ hw hℓ)
  have hG2B : Good F oP.store B.toFinset :=
    hG1B.transfer' (agreeOn_of_halts hPh fun ℓ hℓ hw => hPwG _ ℓ hw hℓ)
  have hclog : Nat.clog 2 B.length < n := clog_lt_of_le (by omega) (by omega)
  have hroot : ∀ x ∈ A, ∃ w ∈ B,
      oP.store.mem (treeAddr n x mid (Nat.clog 2 B.length) 0) = ((w : ℕ) : ℤ) := fun x hx =>
    tree_entry_mem (hPt x hx).1 le_rfl le_rfl (by rw [roundSize_clog (by omega)]; omega)
  -- merging
  obtain ⟨oM, hMh, hMroot, hMw, hMr, hMwk, hMd⟩ := hmerge oP.store lo mid A B hR2
    (hid2.ordOK (by omega)) hdisj hmn (fun x hx => by
      obtain ⟨w, hw, he⟩ := hroot x hx
      exact ⟨_, hclog, w, hw, (hPt x hx).2, he⟩)
  have hMwS : ∀ ℓ ∈ oM.writes, ℓ ∈ Owned n (blockSet n lo hi) := by
    intro ℓ hℓ
    obtain ⟨x, hx, a, ha, -, h⟩ := hMw ℓ hℓ
    rcases h with ⟨w, hw, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨x, hxS x hx, locOwner_cut x.2 a.2 hw⟩
    · exact ⟨x, hxS x hx, locOwner_table x.2 a.2⟩
    · exact ⟨a, hyS a ha, locOwner_table a.2 x.2⟩
    · exact ⟨x, hxS x hx, locOwner_lam x.2 a.2⟩
    · exact ⟨a, hyS a ha, locOwner_lam a.2 x.2⟩
  have hMwA : ∀ ℓ ∈ oM.writes, ℓ ∉ goodCells n A.toFinset := by
    intro ℓ hℓ
    obtain ⟨x, hx, a, ha, -, h⟩ := hMw ℓ hℓ
    exact pair_not_goodCells (fun h' => hxA a (List.mem_toFinset.1 h'.2) (List.mem_toFinset.2 ha)) h
  have hMwB : ∀ ℓ ∈ oM.writes, ℓ ∉ goodCells n B.toFinset := by
    intro ℓ hℓ
    obtain ⟨x, hx, a, ha, -, h⟩ := hMw ℓ hℓ
    exact pair_not_goodCells (fun h' => hxA x hx h'.1) h
  have hMwT : ∀ ℓ ∈ oM.writes, ∀ x' : Fin n, ℓ ∉ treeCells n x' mid := by
    intro ℓ hℓ x'
    obtain ⟨x, hx, a, ha, -, h⟩ := hMw ℓ hℓ
    exact pair_not_treeCells x'.2 hmn h
  obtain ⟨hR3, hid3⟩ := ready_idOrd_of_halts hR2 hid2 hMh hMwS
  have hG3A : Good F oM.store A.toFinset :=
    hG2A.transfer' (agreeOn_of_halts hMh fun ℓ hℓ hw => hMwA ℓ hw hℓ)
  have hG3B : Good F oM.store B.toFinset :=
    hG2B.transfer' (agreeOn_of_halts hMh fun ℓ hℓ hw => hMwB ℓ hw hℓ)
  have htree3 : ∀ x ∈ A, IsRecursionTree oM.store.mem x mid B := by
    intro x hx
    refine isRecursionTree_congr (hPt x hx).1 (blockList_nodup _ _ _) (by omega) fun a ha => ?_
    refine hMh.frame_mem fun hw => ?_
    rcases ha with h | h | h
    · exact hMwT _ hw x h
    · exact hMwB _ hw (Or.inl (Or.inl h))
    · obtain ⟨y, hy, z, hz, hs⟩ := ptrCells_cut hG2B h
      exact hMwB _ hw (Or.inr ⟨y, hy, z, hz, hs⟩)
  have hroot3 : ∀ x ∈ A, ∀ a : Fin n,
      oM.store.mem (treeAddr n x mid (Nat.clog 2 B.length) 0) = ((a : ℕ) : ℤ) →
      GoodEntry F oM.store (insert x B.toFinset) x a := by
    intro x hx a ha
    have hfr : oM.store.mem (treeAddr n x mid (Nat.clog 2 B.length) 0) =
        oP.store.mem (treeAddr n x mid (Nat.clog 2 B.length) 0) :=
      hMh.frame_mem fun hw => hMwT _ hw x ⟨_, hclog, 0, by omega, rfl⟩
    rw [hfr] at ha
    have hrv : rootValue n oP.store.mem x mid = ((a : ℕ) : ℤ) := by
      unfold rootValue; rw [(hPt x hx).2]; simpa using ha
    obtain ⟨w, hw, he⟩ := hroot x hx
    have haw : a = w := Fin.ext (by rw [ha] at he; exact_mod_cast he)
    subst haw
    refine (hMroot x hx a hrv).mono ?_
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hw)
  -- assigning
  obtain ⟨oAs, hAsh, hAsc, hAsw, hAsr, hAswk, hAsd⟩ := hassign oM.store lo mid A B hR3 hBne
    (hid3.ordOK (by omega)) (hid3.ordOK (by omega)) hdisj hG3B
    (fun x hx => ⟨htree3 x hx, hroot3 x hx⟩)
  have hAswS : ∀ ℓ ∈ oAs.writes, ℓ ∈ Owned n (blockSet n lo hi) := by
    intro ℓ hℓ
    obtain ⟨x, hx, e, he, h⟩ := hAsw ℓ hℓ
    have he' := hBS he
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨x, hxS x hx, locOwner_table x.2 e.2⟩
    · exact ⟨e, he', locOwner_table e.2 x.2⟩
    · exact ⟨x, hxS x hx, locOwner_lam x.2 e.2⟩
    · exact ⟨e, he', locOwner_lam e.2 x.2⟩
  have hAswA : ∀ ℓ ∈ oAs.writes, ℓ ∉ goodCells n A.toFinset := by
    intro ℓ hℓ
    obtain ⟨x, hx, e, he, h⟩ := hAsw ℓ hℓ
    exact pair_not_goodCells (fun h' => Finset.disjoint_left.1 hdisj h'.2 he) (Or.inr h)
  have hAswB : ∀ ℓ ∈ oAs.writes, ℓ ∉ goodCells n B.toFinset := by
    intro ℓ hℓ
    obtain ⟨x, hx, e, he, h⟩ := hAsw ℓ hℓ
    exact pair_not_goodCells (fun h' => hxA x hx h'.1) (Or.inr h)
  have hG4A : Good F oAs.store A.toFinset :=
    hG3A.transfer' (agreeOn_of_halts hAsh fun ℓ hℓ hw => hAswA ℓ hw hℓ)
  have hG4B : Good F oAs.store B.toFinset :=
    hG3B.transfer' (agreeOn_of_halts hAsh fun ℓ hℓ hw => hAswB ℓ hw hℓ)
  have hG4 : Good F oAs.store (blockSet n lo hi) := by
    intro u hu v hv huv
    have hsplit : ∀ w ∈ blockSet n lo hi, w ∈ A.toFinset ∨ w ∈ B.toFinset := by
      intro w hw; rw [memS] at hw; rw [memA, memB]; omega
    rcases hsplit u hu with hu' | hu' <;> rcases hsplit v hv with hv' | hv'
    · exact (hG4A u hu' v hv' huv).mono hAS
    · refine (hAsc u (List.mem_toFinset.1 hu') v (List.mem_toFinset.1 hv')).mono ?_
      exact Finset.insert_subset hu hBS
    · refine (hAsc v (List.mem_toFinset.1 hv') u (List.mem_toFinset.1 hu')).symm.mono ?_
      exact Finset.insert_subset hv hBS
    · exact (hG4B u hu' v hv' huv).mono hBS
  -- the program
  rw [hAl, hBl] at hPh hAsh
  rw [hAl] at hMh
  have eargs : ∀ {σ' : Store ℝ}, EvalListTo (machine P) σ' V3
      [.var 0, .var 3 - .var 0, .var 3, .var 1 - .var 3]
      [(lo : ℤ), ((mid - lo : ℕ) : ℤ), (mid : ℤ), ((hi - mid : ℕ) : ℤ)] ∅ := fun {σ'} =>
    evalListTo_cons (ev _ 0 lo v0 (by omega))
      (evalListTo_cons (evalTo_natSub (ev _ 3 mid v3 (by omega)) (ev _ 0 lo v0 (by omega))
        (by omega) (by omega))
      (evalListTo_cons (ev _ 3 mid v3 (by omega))
      (evalListTo_cons (evalTo_natSub (ev _ 1 hi v1 (by omega)) (ev _ 3 mid v3 (by omega))
        (by omega) (by omega)) evalListTo_nil)))
  have eargs3 : ∀ {σ' : Store ℝ}, EvalListTo (machine P) σ' V3
      [.var 0, .var 3 - .var 0, .var 3]
      [(lo : ℤ), ((mid - lo : ℕ) : ℤ), (mid : ℤ)] ∅ := fun {σ'} =>
    evalListTo_cons (ev _ 0 lo v0 (by omega))
      (evalListTo_cons (evalTo_natSub (ev _ 3 mid v3 (by omega)) (ev _ 0 lo v0 (by omega))
        (by omega) (by omega))
      (evalListTo_cons (ev _ 3 mid v3 (by omega)) evalListTo_nil))
  apply spec_of_halts (body := subsetBody) rfl
  simp only [subsetBody, block]
  apply spec_seq
  apply spec_setVar (S := ∅) (evalTo_natSub (ev (frame [(lo : ℤ), (hi : ℤ)]) 1 hi rfl hhi)
    (ev (frame [(lo : ℤ), (hi : ℤ)]) 0 lo rfl (by omega)) (by omega) (by omega))
  intro r hr
  apply spec_ite (S := ∅) (evalTo_le (ev _ 2 (hi - lo) (by simp) (by omega))
    (evalTo_natConst 1 (by omega)))
  rw [if_neg (by simp; omega)]
  apply spec_ite (S := ∅) (evalTo_eq (ev _ 2 (hi - lo) (by simp) (by omega))
    (evalTo_natConst 2 hW2))
  rw [if_neg (by simp; omega)]
  apply spec_seq
  apply spec_setVar (S := ∅) (evalTo_natAdd (ev _ 0 lo (by simp [frame]) (by omega))
    (evalTo_natDiv (ev _ 2 (hi - lo) (by simp) (by omega)) (evalTo_natConst 2 hW2) (by omega))
    (by omega))
  intro r2 hr2
  dsimp only
  apply spec_seq
  apply spec_parFor2 (S := ∅) (evalTo_natConst 0 (by omega)) (evalTo_natConst 2 hW2) gA gB hgA hgB
    hcomp
  intro r3 hr3
  dsimp only [parOutcome]
  apply spec_seq
  apply spec_call_halts eargs ⟨oP, hPh, rfl⟩
  rintro _ rfl r4 hr4
  dsimp only
  apply spec_seq
  apply spec_call_halts eargs3 ⟨oM, hMh, rfl⟩
  rintro _ rfl r5 hr5
  dsimp only
  apply spec_call_halts eargs ⟨oAs, hAsh, rfl⟩
  rintro _ rfl r6 hr6
  dsimp only
  intro r7 hr7 r8 hr8
  simp only [Finset.subset_empty] at hr hr2 hr3 hr4 hr5 hr6 hr7 hr8
  subst hr hr2 hr3 hr4 hr5 hr6 hr7 hr8
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.foldr_cons, List.foldr_nil, Finset.empty_union, Finset.union_empty]
  have hml : mid - lo = (hi - lo) / 2 := by omega
  simp only [hAl, hBl, hml] at hPwk hMwk hAswk hPd hAsd
  refine ⟨hG4, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩
  · simp only [Finset.mem_union] at hℓ
    rw [gAw, gBw] at hℓ
    rcases hℓ with (h | h) | h | h | h
    · exact hOA (hAw ℓ h)
    · exact hOB (hBw ℓ h)
    · exact hOA (hPwO ℓ h)
    · exact hMwS ℓ h
    · exact hAswS ℓ h
  · simp only [Finset.mem_union] at hℓ
    rcases hℓ with (h | h) | h | h | h
    · rcases hAr ℓ (gAr h) with h' | h'
      · exact Or.inl (hOA h')
      · exact Or.inr h'
    · rcases hBr ℓ (gBr h) with h' | h'
      · exact Or.inl (hOB h')
      · exact Or.inr h'
    · rcases hPr ℓ h with h' | ⟨x, hx, j, hj, i, hi, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ | h'
      · exact Or.inr h'
      · exact Or.inl ⟨x, hxS x hx, locOwner_tree x.2 hmn hj hi⟩
      · exact Or.inl ⟨u, hBS hu, locOwner_table u.2 v.2⟩
      · exact Or.inl (hOB (ptrCells_owned hG1B h'))
    · rcases hMr ℓ h with h' | ⟨x, hx, ⟨j, hj, i, hi, rfl⟩ | rfl | ⟨a, ha, rfl⟩⟩
      · exact Or.inr h'
      · exact Or.inl ⟨x, hxS x hx, locOwner_tree x.2 hmn hj hi⟩
      · exact Or.inl ⟨x, hxS x hx, locOwner_rounds x.2 hmn⟩
      · exact Or.inl ⟨x, hxS x hx, locOwner_lam x.2 a.2⟩
    · rcases hAsr ℓ h with h' | ⟨x, hx, j, hj, i, hi, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ |
        ⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
      · exact Or.inr h'
      · exact Or.inl ⟨x, hxS x hx, locOwner_tree x.2 hmn hj hi⟩
      · exact Or.inl ⟨u, hAS hu, locOwner_table u.2 v.2⟩
      · exact Or.inl ⟨u, hBS hu, locOwner_table u.2 v.2⟩
      · exact Or.inl ⟨u, hAS hu, locOwner_lam u.2 v.2⟩
      · exact Or.inl ⟨u, hBS hu, locOwner_lam u.2 v.2⟩
  · rw [gAwk, gBwk]
    generalize c1 * ((hi - lo) / 2 * (hi - mid) + 1) = X1 at *
    generalize c3 * ((hi - lo) / 2 * (hi - mid) + 1) = X3 at *
    generalize (hi - lo) / 2 * (WP + c2) = X2 at *
    omega
  · rw [gAd, gBd]
    generalize c1 * (Nat.clog 2 (hi - mid) + 1) = X1 at *
    generalize c3 * (Nat.clog 2 (hi - mid) + 1) = X3 at *
    have : max (oA.depth + 2) (max (oB.depth + 2) 0) = max oA.depth oB.depth + 2 := by
      simp only [max_def]; split_ifs <;> omega
    rw [this]
    omega

/-! ## Arithmetic of the recurrences -/

theorem clog_two_two : Nat.clog 2 2 = 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (le_refl 2)]
  norm_num

theorem work_arith {c1 c2 c3 WP a b k wA wB : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hk : Nat.clog 2 a ≤ k)
    (hwA : wA ≤ (2 * (c1 + c2 + c3) + 30) * (a * Nat.clog 2 a * WP + a ^ 2 + 1))
    (hwB : wB ≤ (2 * (c1 + c2 + c3) + 30) * (b * k * WP + b ^ 2 + 1)) :
    wA + wB + c1 * (a * b + 1) + (a * (WP + c2) + c2) + c3 * (a * b + 1) + 12 ≤
      (2 * (c1 + c2 + c3) + 30) * ((a + b) * (k + 1) * WP + (a + b) ^ 2 + 1) := by
  set C := c1 + c2 + c3 with hC
  have h1 : a * Nat.clog 2 a * WP ≤ a * k * WP := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  have hwA' : wA ≤ (2 * C + 30) * (a * k * WP + a ^ 2 + 1) :=
    le_trans hwA (Nat.mul_le_mul_left _ (by omega))
  have hX : 2 ≤ a * b := by nlinarith
  have hab' : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have hR : (2 * C + 30) * ((a + b) * (k + 1) * WP + (a + b) ^ 2 + 1) + (2 * C + 30) =
      (2 * C + 30) * (a * k * WP + a ^ 2 + 1) + (2 * C + 30) * (b * k * WP + b ^ 2 + 1) +
        (2 * C + 30) * ((a + b) * WP) + (2 * C + 30) * (2 * (a * b)) := by ring
  have hWP : a * WP ≤ (2 * C + 30) * ((a + b) * WP) := by
    calc a * WP ≤ (a + b) * WP := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * C + 30) * ((a + b) * WP) := Nat.le_mul_of_pos_left _ (by omega)
  generalize a * b = X at *
  have e1 := Nat.mul_le_mul_left c1 hX
  have e2 := Nat.mul_le_mul_left c2 hX
  have e3 := Nat.mul_le_mul_left c3 hX
  have e4 := Nat.mul_le_mul_left c2 hab'
  have hCX : C * X = c1 * X + c2 * X + c3 * X := by rw [hC]; ring
  have key2 : c1 * (X + 1) + a * c2 + c2 + c3 * (X + 1) + 12 + (2 * C + 30) ≤
      (2 * C + 30) * (2 * X) := by
    have : (2 * C + 30) * (2 * X) = 4 * (C * X) + 60 * X := by ring
    rw [this, hCX]
    have : c1 * (X + 1) = c1 * X + c1 := by ring
    have h' : c3 * (X + 1) = c3 * X + c3 := by ring
    rw [this, h', hC]
    rw [mul_comm c2 a] at e4
    omega
  have : a * (WP + c2) = a * WP + a * c2 := by ring
  rw [this]
  omega

theorem depth_arith {c1 c2 c3 DP k dA dB : ℕ}
    (hA : dA ≤ (c1 + c2 + c3 + 30) * (k * DP + k ^ 2 + 1))
    (hB : dB ≤ (c1 + c2 + c3 + 30) * (k * DP + k ^ 2 + 1)) :
    max dA dB + c1 * (k + 1) + (DP + c2) + c3 * (k + 1) + 10 ≤
      (c1 + c2 + c3 + 30) * ((k + 1) * DP + (k + 1) ^ 2 + 1) := by
  have hm : max dA dB ≤ (c1 + c2 + c3 + 30) * (k * DP + k ^ 2 + 1) := max_le hA hB
  have hR : (c1 + c2 + c3 + 30) * ((k + 1) * DP + (k + 1) ^ 2 + 1) =
      (c1 + c2 + c3 + 30) * (k * DP + k ^ 2 + 1) + (c1 + c2 + c3 + 30) * (DP + 2 * k + 1) := by
    ring
  have key : c1 * (k + 1) + (DP + c2) + c3 * (k + 1) + 10 ≤
      (c1 + c2 + c3 + 30) * (DP + 2 * k + 1) := by nlinarith
  omega

/-! ## Strong induction on the block size -/

theorem main {n : ℕ} {F : Finset (Fin n) → ℝ} {P : Oracle ℝ n} {DP WP c1 c2 c3 : ℕ}
    (hF : IsSymmetricCutFunction F) (hP : IsMincutOracle F P)
    (hB : ∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP)
    (hprune : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
      (∀ u ∈ LB, ∀ v ∈ LB, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
        cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
      ∃ o, Halts (machine P) algorithms Prog.pPruneEdges
          [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
        (∀ x ∈ LA, IsRecursionTree o.store.mem x lb LB ∧
          o.store.mem (roundsAddr n x lb) = (Nat.clog 2 LB.length : ℤ)) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨ ℓ = Loc.word (roundsAddr n x lb)) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
          ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨ ℓ ∈ ptrCells n σ.mem LB.toFinset) ∧
        o.work ≤ c1 * (LA.length * LB.length + 1) ∧ o.depth ≤ c1 * (Nat.clog 2 LB.length + 1))
    (hmerge : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → OrdOK σ la LA → Disjoint LA.toFinset LB.toFinset → lb < n →
      (∀ x ∈ LA, ∃ r < n, ∃ a ∈ LB, σ.mem (roundsAddr n x lb) = (r : ℤ) ∧
        σ.mem (treeAddr n x lb r 0) = ((a : ℕ) : ℤ)) →
      ∃ o, Halts (machine P) algorithms Prog.pMergeQueries [(la : ℤ), (LA.length : ℤ), (lb : ℤ)] σ o ∧
        (∀ x ∈ LA, ∀ a : Fin n, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) →
          GoodEntry F o.store {x, a} x a) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ∃ a ∈ LB, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) ∧
          (ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨ ℓ = Loc.word (tableAddr n a x) ∨
            ℓ = Loc.real (lamAddr n x a) ∨ ℓ = Loc.real (lamAddr n a x))) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨
          ℓ = Loc.word (roundsAddr n x lb) ∨ ∃ a ∈ LB, ℓ = Loc.real (lamAddr n x a)) ∧
        o.work ≤ LA.length * (WP + c2) + c2 ∧ o.depth ≤ DP + c2)
    (hassign : ∀ (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
      IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
      Good F σ LB.toFinset →
      (∀ x ∈ LA, IsRecursionTree σ.mem x lb LB ∧
        ∀ a : Fin n, σ.mem (treeAddr n x lb (Nat.clog 2 LB.length) 0) = ((a : ℕ) : ℤ) →
          GoodEntry F σ (insert x LB.toFinset) x a) →
      ∃ o, Halts (machine P) algorithms Prog.pAssign
          [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
        (∀ x ∈ LA, ∀ y ∈ LB, GoodEntry F o.store (insert x LB.toFinset) x y) ∧
        (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ assignCells n x LB.toFinset) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
          ℓ ∈ tableCells n LA.toFinset LB.toFinset ∨ ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨
          ℓ ∈ lamCells n LA.toFinset LB.toFinset ∨ ℓ ∈ lamCells n LB.toFinset LB.toFinset) ∧
        o.work ≤ c3 * (LA.length * LB.length + 1) ∧ o.depth ≤ c3 * (Nat.clog 2 LB.length + 1))
    : ∀ (s : ℕ) (σ : Store ℝ) (lo hi : ℕ), hi - lo = s → IsReady n σ → IdOrd (n := n) σ →
      lo ≤ hi → hi ≤ n →
      ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), (hi : ℤ)] σ o ∧
        Good F o.store (blockSet n lo hi) ∧
        (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo hi)) ∧
        (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo hi) ∨ ℓ ∈ SharedLoc n) ∧
        o.work ≤ (2 * (c1 + c2 + c3) + 30) * (s * Nat.clog 2 s * WP + s ^ 2 + 1) ∧
        o.depth ≤ (c1 + c2 + c3 + 30) * (Nat.clog 2 s * DP + Nat.clog 2 s ^ 2 + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro σ lo hi hs hσ hid hle hhi
  rcases (show s ≤ 1 ∨ s = 2 ∨ 3 ≤ s by omega) with h1 | h2 | h3
  · obtain ⟨o, ho, hg, hw, hr, hwk, hd⟩ := case_small (F := F) (P := P) (σ := σ) hle (by omega) hhi
    refine ⟨o, ho, hg, hw, hr, le_trans hwk ?_, le_trans hd ?_⟩
    · calc 3 ≤ (2 * (c1 + c2 + c3) + 30) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    · calc 3 ≤ (c1 + c2 + c3 + 30) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · obtain rfl : hi = lo + 2 := by omega
    obtain ⟨o, ho, hg, hw, hr, hwk, hd⟩ := case_two (F := F) hP hB (σ := σ) hσ hid hhi
    subst h2
    rw [clog_two_two]
    refine ⟨o, ho, hg, hw, hr, le_trans hwk ?_, le_trans hd ?_⟩
    · nlinarith
    · nlinarith
  · set mid := lo + (hi - lo) / 2 with hmid
    obtain ⟨oA, hA, hAg, hAw, hAr, hAwk, hAd⟩ :=
      ih (s / 2) (by omega) σ lo mid (by omega) hσ hid (by omega) (by omega)
    obtain ⟨oB, hB', hBg, hBw, hBr, hBwk, hBd⟩ :=
      ih (s - s / 2) (by omega) σ mid hi (by omega) hσ hid (by omega) hhi
    obtain ⟨o, ho, hg, hw, hr, hwk, hd⟩ := case_step hF hP hB hprune hmerge hassign hσ hid
      (by omega) hhi hA hAg hAw hAr hB' hBg hBw hBr
    have key : hi - (lo + s / 2) = s - s / 2 := by omega
    simp only [hs, key] at hwk hd
    refine ⟨o, ho, hg, hw, hr, ?_, ?_⟩
    · have hcl : Nat.clog 2 s = Nat.clog 2 (s - s / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        congr 2; omega
      have hs' : s / 2 + (s - s / 2) = s := by omega
      refine le_trans hwk ?_
      rw [hcl]
      have := work_arith (c1 := c1) (c2 := c2) (c3 := c3) (WP := WP) (by omega) (by omega)
        (Nat.clog_mono_right 2 (show s / 2 ≤ s - s / 2 by omega)) hAwk hBwk
      rwa [hs'] at this
    · have hcl : Nat.clog 2 s = Nat.clog 2 (s - s / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        congr 2; omega
      have hka := Nat.clog_mono_right 2 (show s / 2 ≤ s - s / 2 by omega)
      have hA' : oA.depth ≤ (c1 + c2 + c3 + 30) *
          (Nat.clog 2 (s - s / 2) * DP + Nat.clog 2 (s - s / 2) ^ 2 + 1) :=
        le_trans hAd (Nat.mul_le_mul_left _ (by
          have := Nat.mul_le_mul_right DP hka
          have := Nat.pow_le_pow_left hka 2
          omega))
      refine le_trans hd ?_
      rw [hcl]
      exact depth_arith hA' hBd

end SubsetSpecAux

theorem solution : ∃ cW cD : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n) (DP WP : ℕ),
    IsSymmetricCutFunction F → IsMincutOracle F P →
    (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
    ∀ (σ : Store ℝ) (lo hi : ℕ), IsReady n σ → IdOrd (n := n) σ → lo ≤ hi → hi ≤ n →
    ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), (hi : ℤ)] σ o ∧
      Good F o.store (blockSet n lo hi) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo hi)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo hi) ∨ ℓ ∈ SharedLoc n) ∧
      o.work ≤ cW * ((hi - lo) * Nat.clog 2 (hi - lo) * WP + (hi - lo) ^ 2 + 1) ∧
      o.depth ≤ cD * (Nat.clog 2 (hi - lo) * DP + Nat.clog 2 (hi - lo) ^ 2 + 1) := by
  obtain ⟨c1, hc1⟩ := MSTCuts2027.Parallel.Impl.prune_edges_spec
  obtain ⟨c2, hc2⟩ := MSTCuts2027.Parallel.Impl.merge_queries_spec
  obtain ⟨c3, hc3⟩ := MSTCuts2027.Parallel.Impl.assign_spec
  refine ⟨2 * (c1 + c2 + c3) + 30, c1 + c2 + c3 + 30, ?_⟩
  intro n F P DP WP hF hP hB σ lo hi hσ hid hle hhi
  exact SubsetSpecAux.main hF hP hB (hc1 n P)
    (fun σ la lb LA LB => hc2 n F P DP WP σ la lb LA LB hP hB)
    (fun σ la lb LA LB => hc3 n F P σ la lb LA LB hF) (hi - lo) σ lo hi rfl hσ hid hle hhi
