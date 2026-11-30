-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.prune_loop_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:16:42.413849+00:00
-- url     : https://prove2.me/submissions/af8d7577-a9fc-4c1a-bce7-f0e8aab14c09

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_bb.hex_88.Thm_MSTCuts2027_Parallel_Impl_prune_node_spec
open MSTCuts2027.Parallel Prog

namespace PLB

variable {n : ℕ}

private theorem W_bound {t : ℕ} (h : t ≤ 9 * (n + 1) ^ 4) (P : Oracle ℝ n) : t ≤ (machine P).wordMax :=
  pow6_bound h

private theorem n_le_W (P : Oracle ℝ n) : n ≤ (machine P).wordMax := by
  apply W_bound _ P
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  nlinarith [hq]

private theorem roundsBase_le_W (P : Oracle ℝ n) : roundsBase n + n ≤ (machine P).wordMax := by
  apply W_bound _ P
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  unfold roundsBase cutBase treeBase; nlinarith [hq]

private theorem roundsTop_le_W (P : Oracle ℝ n) : roundsBase n + n * n ≤ (machine P).wordMax := by
  apply W_bound _ P
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  unfold roundsBase cutBase treeBase; nlinarith [hq]

private theorem spec_of_runs {M : Machine ℝ n} {Pg : Program} {s : Stmt} {σ : Store ℝ} {vars : ℕ → ℤ}
    {o : Outcome ℝ} {Q : Outcome ℝ → Prop} (h : Runs M Pg s σ vars o) (hq : Q o) :
    Spec M Pg s σ vars Q := ⟨o, h, hq⟩

private theorem spec_parFor0 {M : Machine ℝ n} {Pg : Program} {σ : Store ℝ} {vars : ℕ → ℤ}
    {S : Finset Loc} {Q : Outcome ℝ → Prop} {i : ℕ} {lo hi : Expr} {body : Stmt} {m : ℕ}
    (hlo : EvalTo M σ vars lo 0 S) (hhi : EvalTo M σ vars hi (m : ℤ) S) (g : ℕ → Outcome ℝ)
    (hg : ∀ k < m, Runs M Pg body σ (Function.update vars i (k : ℤ)) (g k))
    (hc : ((List.range m).map g).Pairwise Compatible)
    (h : ∀ r ⊆ S, Q (parOutcome σ vars r ((List.range m).map g))) :
    Spec M Pg (.parFor i lo hi body) σ vars Q := by
  have e : ((m : ℤ) - 0).toNat = m := by simp
  refine spec_parFor hlo hhi g (fun k hk => ?_) (by rw [e]; exact hc) (by rw [e]; exact h)
  rw [e] at hk; simpa using hg k hk

private theorem evalTo_zero {M : Machine ℝ n} {σ : Store ℝ} {vars : ℕ → ℤ} {S : Finset Loc} :
    EvalTo M σ vars (0 : Expr) 0 S := by
  exact evalTo_natConst (M := M) (σ := σ) (vars := vars) (S := S) 0 (Nat.zero_le _)

private theorem congr_le {n : ℕ} {mem mem' : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) (hL : L.Nodup)
    (hl : l + L.length ≤ n)
    (hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    (hag : ∀ a, ((∃ j ≤ J, ∃ i < n, a = treeAddr n x l j i) ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
      (cutBase n ≤ a ∧ a < roundsBase n)) → mem' a = mem a) :
    TreeUpTo mem' x l L J := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hs
  · have hJ0 : J = 0 := by rw [h0] at hJ; simpa using hJ
    subst hJ0
    refine ⟨fun i hi => by rw [h0] at hi; omega, fun j hj => by omega⟩
  have hn : 1 ≤ n := by omega
  have hJn : J < n := lt_of_le_of_lt hJ (clog_lt_of_le (by omega) hn)
  have hsz : ∀ j, roundSize L.length j ≤ n := fun j => le_trans (roundSize_le_self _ j) (by omega)
  have htree : ∀ j i, j ≤ J → i < n → mem' (treeAddr n x l j i) = mem (treeAddr n x l j i) :=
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
    obtain ⟨q, hq, hq1, hq2⟩ := hptr u0 hu0 v0 hv0 hne
    have hpq : p = q := by rw [hp] at hq; exact_mod_cast hq
    subst hpq
    refine ⟨u0, v0, p, ?_, ?_, ?_, ?_⟩
    · rw [htree j (2 * i) (by omega) (by omega)]; exact hu
    · rw [htree j (2 * i + 1) (by omega) (by omega)]; exact hv
    · rw [hag _ (Or.inr (Or.inl ⟨one_le_tableAddr _ _, tableAddr_lt u0.2 v0.2⟩))]; exact hp
    · rw [htree (j + 1) i (by omega) (by omega), hw]
      unfold survivor
      rw [hag (p + x) (Or.inr (Or.inr ⟨by omega, by have := x.2; omega⟩)),
        hag (p + u0) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  · rw [htree (j + 1) _ (by omega) (by have := hsz j; omega),
      htree j _ (by omega) (by have := hsz j; omega)]
    exact hodd h1 h2


private theorem extend {n : ℕ} {mem mem' : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {j : ℕ}
    (h : TreeUpTo mem x l L j) (hj : j < Nat.clog 2 L.length) (hL : L.Nodup)
    (hl : l + L.length ≤ n)
    (hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    (hag : ∀ a, ((∃ j' ≤ j, ∃ i < n, a = treeAddr n x l j' i) ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
      (cutBase n ≤ a ∧ a < roundsBase n)) → mem' a = mem a)
    (hpair : ∀ i, 2 * i + 1 < roundSize L.length j → ∀ (u v : Fin n) (p : ℕ),
      mem (treeAddr n x l j (2 * i)) = ((u : ℕ) : ℤ) →
      mem (treeAddr n x l j (2 * i + 1)) = ((v : ℕ) : ℤ) → mem (tableAddr n u v) = (p : ℤ) →
      mem' (treeAddr n x l (j + 1) i) = survivor mem p x u v)
    (hodd : roundSize L.length j % 2 = 1 → 1 < roundSize L.length j →
      mem' (treeAddr n x l (j + 1) (roundSize L.length j / 2)) =
        mem (treeAddr n x l j (roundSize L.length j - 1))) :
    TreeUpTo mem' x l L (j + 1) := by
  have hs : 1 ≤ L.length := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · rw [h0] at hj; simp at hj
    · exact h0
  have hn : 1 ≤ n := by omega
  have hCn : Nat.clog 2 L.length < n := clog_lt_of_le (by omega) hn
  have hsz : ∀ j, roundSize L.length j ≤ n := fun j => le_trans (roundSize_le_self _ j) (by omega)
  have h' := congr_le h hj.le hL hl hptr hag
  refine ⟨h'.1, fun j' hj' => ?_⟩
  rcases Nat.lt_or_ge j' j with hlt | hge
  · exact h'.2 j' hlt
  have hjj : j' = j := by omega
  subst hjj
  have htree : ∀ i, i < n → mem' (treeAddr n x l j' i) = mem (treeAddr n x l j' i) :=
    fun i hi => hag _ (Or.inl ⟨j', le_rfl, i, hi, rfl⟩)
  have hszj := hsz j'
  refine ⟨fun i hi => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨u, hu, hue⟩ := tree_entry_mem h hj.le (j := j') (i := 2 * i) le_rfl (by omega)
    obtain ⟨v, hv, hve⟩ := tree_entry_mem h hj.le (j := j') (i := 2 * i + 1) le_rfl hi
    have hne : u ≠ v := by
      intro huv
      have := tree_entries_ne h hj.le hL (j := j') (i := 2 * i) (i' := 2 * i + 1) le_rfl
        (by omega) hi (by omega)
      rw [hue, hve, huv] at this; exact this rfl
    obtain ⟨p, hp, hp1, hp2⟩ := hptr u hu v hv hne
    refine ⟨u, v, p, ?_, ?_, ?_, ?_⟩
    · rw [htree _ (by omega)]; exact hue
    · rw [htree _ (by omega)]; exact hve
    · rw [hag _ (Or.inr (Or.inl ⟨one_le_tableAddr _ _, tableAddr_lt u.2 v.2⟩))]; exact hp
    · rw [hpair i hi u v p hue hve hp]
      unfold survivor
      rw [hag (p + x) (Or.inr (Or.inr ⟨by omega, by have := x.2; omega⟩)),
        hag (p + u) (Or.inr (Or.inr ⟨by omega, by have := u.2; omega⟩))]
  · rw [hodd h1 h2, htree _ (by omega)]

/-- Post-condition of the loop started at round `j` on memory `σ`. -/
private def LoopPost (n : ℕ) (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (j : ℕ) (K : ℕ)
    (o : Outcome ℝ) : Prop :=
  TreeUpTo o.store.mem x l L (Nat.clog 2 L.length) ∧
  o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
  (∀ ℓ ∈ o.writes, ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l)) ∧
  (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
    ℓ ∈ tableCells n L.toFinset L.toFinset ∨ ℓ ∈ ptrCells n σ.mem L.toFinset) ∧
  o.work ≤ K * roundSize L.length j ∧ o.depth ≤ K * (Nat.clog 2 L.length - j + 1)

private theorem loop_base (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (j : ℕ)
    (hσ : IsReady n σ) (hL : L ≠ []) (hnd : L.Nodup) (hl : l + L.length ≤ n)
    (hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    (hjC : j = Nat.clog 2 L.length) (hT : TreeUpTo σ.mem x l L j) :
    ∃ o, Halts (machine P) algorithms pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      LoopPost n σ x l L j 20 o := by
  have hs : 1 ≤ L.length := List.length_pos_of_ne_nil hL
  have hn : 1 ≤ n := by omega
  have hCn : Nat.clog 2 L.length < n := clog_lt_of_le (by omega) hn
  have hc1 : roundSize L.length j = 1 := by rw [hjC]; exact roundSize_clog hs
  have hnW := n_le_W P
  apply spec_of_halts (body := pruneLoopBody) rfl
  simp only [pruneLoopBody, block]
  refine spec_ite (S := ∅) (evalTo_le (evalTo_natVar (i := 3) rfl (by omega))
    (evalTo_natConst 1 (by omega))) ?_
  rw [if_pos (by simp [hc1])]
  have hra := evalTo_eRounds (M := machine P) (σ := σ) (S := {Loc.word 0})
    (vars := frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)]) hσ.1
    (by simp) le_rfl (evalTo_natVar (i := 0) rfl (by omega)) (evalTo_natVar (i := 1) rfl (by omega))
    x.2.le (by omega)
  refine spec_write hra (le_of_lt (lt_of_lt_of_le (roundsAddr_lt x.2 (show l < n by omega))
      (roundsTop_le_W P))) (evalTo_natVar (i := 2) rfl (by omega)) ?_
  intro r hr r' hr'
  have hag : ∀ a, a ≠ roundsAddr n x l →
      (Function.update σ.mem (roundsAddr n x l) (j : ℤ)) a = σ.mem a := fun a ha => by
    simp [Function.update, ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hjC]
    refine TreeUpTo.congr hT (by omega) hnd hl hptr (fun a ha => hag a ?_)
    have h1 := roundsAddr_ge (n := n) x l
    rintro rfl
    rcases ha with ⟨j', hj', i, hi, he⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · have := treeAddr_lt x.2 (show l < n by omega) hj' hi
      have := cutBase_le_roundsBase (n := n); simp at he; omega
    · have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
      have := cutBase_le_roundsBase (n := n); omega
    · omega
  · simp [hjC]
  · intro ℓ hℓ; right; simpa using hℓ
  · intro ℓ hℓ
    simp only [Finset.mem_union] at hℓ
    rcases hℓ with h | h
    · have := hr' h; simp at this
    · left; simpa using hr h
  · simp [hc1]
  · simp [hjC]

private theorem tree_new_notin {x l j i i' u v p : ℕ} (hii : i ≠ i') (hx : x < n) (hl : l < n)
    (hj : j + 1 < n) (hi : i < n) (hi' : 2 * i' + 1 < n) (hu : u < n) (hv : v < n) (hp : cutBase n ≤ p) :
    Loc.word (treeAddr n x l (j + 1) i) ∉ pruneNodeReads n x l j i' u v p := by
  have ht := treeAddr_lt hx hl hj hi
  have hg := treeAddr_ge (n := n) x l (j + 1) i
  have h1 := table_lt_treeBase (n := n)
  simp only [pruneNodeReads, Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold treeBase at hg; omega
  · intro h; have := (treeAddr_inj hl hj hi hl (by omega) (by omega) h).2.2.1; omega
  · intro h; have := (treeAddr_inj hl hj hi hl (by omega) (by omega) h).2.2.1; omega
  · intro h
    have := tableAddr_lt (n := n) hu hv
    omega
  · omega
  · omega
  · intro h; exact hii (treeAddr_inj hl hj hi hl hj (by omega) h).2.2.2

private theorem ready_of_runs {P : Oracle ℝ n} {s : Stmt} {σ : Store ℝ} {vars : ℕ → ℤ} {o : Outcome ℝ}
    (hσ : IsReady n σ) (h : Runs (machine P) algorithms s σ vars o) (h0 : Loc.word 0 ∉ o.writes) :
    IsReady n o.store := by
  refine ⟨by rw [h.frame_mem h0]; exact hσ.1, ?_⟩
  obtain ⟨fuel, hr⟩ := h
  have hW : 1 ≤ (machine P).wordMax := by
    show 1 ≤ wordBound n; unfold wordBound; exact Nat.one_le_pow _ _ (by omega)
  exact run_wordsOK hW fuel _ σ _ o hr hσ.2

private theorem thread (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l j c k u v p : ℕ)
    (hσ : IsReady n σ) (hl : l < n) (hj1 : j + 1 < n) (hk : 2 * k + 1 < n) (hu : u < n) (hv : v < n)
    (h1 : σ.mem (treeAddr n x l j (2 * k)) = (u : ℤ))
    (h2 : σ.mem (treeAddr n x l j (2 * k + 1)) = (v : ℤ))
    (h3 : σ.mem (tableAddr n u v) = (p : ℤ)) (hp : p + n ≤ roundsBase n) :
    ∃ o, Runs (machine P) algorithms (.call pPruneNode [.var 0, .var 1, .var 2, .var 4]) σ
        (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4 (k : ℤ)) o ∧
      o.store = { σ with mem := Function.update σ.mem (treeAddr n x l (j + 1) k) (survivor σ.mem p x u v) } ∧
      o.reads ⊆ pruneNodeReads n x l j k u v p ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) k)} ∧ o.work ≤ 11 ∧ o.depth ≤ 11 := by
  have hnW := n_le_W P
  have hpW : p + n ≤ wordBound n := le_trans (by omega) (roundsBase_le_W P)
  have hS := spec_call_halts (M := machine P) (P := algorithms) (S := ∅)
    (σ := σ) (vars := Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4 (k : ℤ))
    (f := pPruneNode) (args := [.var 0, .var 1, .var 2, .var 4])
    (Q := fun o => o.store = { σ with mem := Function.update σ.mem (treeAddr n x l (j + 1) k) (survivor σ.mem p x u v) } ∧
      o.reads ⊆ pruneNodeReads n x l j k u v p ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) k)} ∧ o.work ≤ 11 ∧ o.depth ≤ 11)
    (evalListTo_cons (evalTo_natVar (i := 0) rfl (by have := x.2; omega))
      (evalListTo_cons (evalTo_natVar (i := 1) rfl (by omega))
        (evalListTo_cons (evalTo_natVar (i := 2) rfl (by omega))
          (evalListTo_cons (evalTo_natVar (i := 4) rfl (by omega)) evalListTo_nil))))
    (Impl.prune_node_spec n P σ x l j k u v p hσ x.2 hl hj1 hk hu hv h1 h2 h3 hpW)
    (fun o ho r hr => by
      obtain ⟨hs, hrd, hw, hwk, hd⟩ := ho
      refine ⟨hs, ?_, hw, by simp; omega, by simp; omega⟩
      have : r = ∅ := Finset.subset_empty.1 hr
      subst this; simpa using hrd)
  obtain ⟨o, ho, hq⟩ := hS
  exact ⟨o, ho, hq⟩

private theorem step2 (P : Oracle ℝ n) (σ1 : Store ℝ) (x : Fin n) (l j c : ℕ) (hσ1 : IsReady n σ1)
    (hl : l < n) (hj1 : j + 1 < n) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    ∃ o2, Runs (machine P) algorithms
      (.ite (.eq (Expr.var 3 - 2 * (Expr.var 3 / 2)) 1)
        (.write (eTree (.var 0) (.var 1) (Expr.var 2 + 1) (Expr.var 3 / 2))
          (.read (eTree (.var 0) (.var 1) (.var 2) (Expr.var 3 - 1))))
        .skip) σ1 (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) o2 ∧
      o2.vars = frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)] ∧
      (∀ a, a ≠ treeAddr n x l (j + 1) (c / 2) → o2.store.mem a = σ1.mem a) ∧
      (c % 2 = 1 → o2.store.mem (treeAddr n x l (j + 1) (c / 2)) =
        σ1.mem (treeAddr n x l j (c - 1))) ∧
      (∀ ℓ ∈ o2.reads, ℓ = Loc.word 0 ∨ ℓ = Loc.word (treeAddr n x l j (c - 1))) ∧
      (∀ ℓ ∈ o2.writes, ℓ = Loc.word (treeAddr n x l (j + 1) (c / 2))) ∧
      o2.work ≤ 2 ∧ o2.depth ≤ 2 := by
  have hnW := n_le_W P
  have hx := x.2
  set vars := frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)] with hvars
  set S : Finset Loc := {Loc.word 0, Loc.word (treeAddr n x l j (c - 1))} with hSdef
  have h0S : Loc.word 0 ∈ S := by simp [S]
  have hcond := evalTo_eq (M := machine P) (σ := σ1) (vars := vars) (S := S)
    (evalTo_natSub (evalTo_natVar (i := 3) rfl (by omega))
      (evalTo_natMul (evalTo_natConst 2 (by omega))
        (evalTo_natDiv (evalTo_natVar (i := 3) rfl (by omega)) (evalTo_natConst 2 (by omega))
          (by omega)) (by omega)) (by omega) (by omega))
    (evalTo_natConst 1 (by omega))
  have hsp : Spec (machine P) algorithms
      (.ite (.eq (Expr.var 3 - 2 * (Expr.var 3 / 2)) 1)
        (.write (eTree (.var 0) (.var 1) (Expr.var 2 + 1) (Expr.var 3 / 2))
          (.read (eTree (.var 0) (.var 1) (.var 2) (Expr.var 3 - 1))))
        .skip) σ1 vars (fun o2 => o2.vars = vars ∧
      (∀ a, a ≠ treeAddr n x l (j + 1) (c / 2) → o2.store.mem a = σ1.mem a) ∧
      (c % 2 = 1 → o2.store.mem (treeAddr n x l (j + 1) (c / 2)) =
        σ1.mem (treeAddr n x l j (c - 1))) ∧
      (∀ ℓ ∈ o2.reads, ℓ = Loc.word 0 ∨ ℓ = Loc.word (treeAddr n x l j (c - 1))) ∧
      (∀ ℓ ∈ o2.writes, ℓ = Loc.word (treeAddr n x l (j + 1) (c / 2))) ∧
      o2.work ≤ 2 ∧ o2.depth ≤ 2) := by
    refine spec_ite hcond ?_
    by_cases hodd : c % 2 = 1
    · have e : c - 2 * (c / 2) = 1 := by omega
      rw [if_pos (by rw [e]; simp)]
      have ha := evalTo_eTree (M := machine P) (σ := σ1) (vars := vars) (S := S) hσ1.1 h0S le_rfl
        (evalTo_natVar (i := 0) rfl (by omega)) (evalTo_natVar (i := 1) rfl (by omega))
        (evalTo_natAdd (evalTo_natVar (i := 2) rfl (by omega)) (evalTo_natConst 1 (by omega))
          (by omega))
        (evalTo_natDiv (evalTo_natVar (i := 3) rfl (by omega)) (evalTo_natConst 2 (by omega))
          (by omega)) hx.le hl.le hj1.le (by omega)
      have hb := evalTo_eTree (M := machine P) (σ := σ1) (vars := vars) (S := S) hσ1.1 h0S le_rfl
        (evalTo_natVar (i := 0) rfl (by omega)) (evalTo_natVar (i := 1) rfl (by omega))
        (evalTo_natVar (i := 2) rfl (by omega))
        (evalTo_natSub (evalTo_natVar (i := 3) rfl (by omega)) (evalTo_natConst 1 (by omega))
          hc1 (by omega)) hx.le hl.le (by omega) (by omega)
      have hlt1 := treeAddr_lt hx hl hj1 (show c / 2 < n by omega)
      have hlt2 := treeAddr_lt hx hl (show j < n by omega) (show c - 1 < n by omega)
      have hcr := cutBase_le_roundsBase (n := n)
      have hrw := roundsBase_le_W P
      refine spec_write ha (by omega) (evalTo_read hb (by omega) (by simp [S]) (hσ1.2 _)) ?_
      intro r hr r' hr'
      refine ⟨rfl, fun a ha => by simp [Function.update, ha], fun _ => by simp, ?_, ?_,
        by simp, by simp⟩
      · intro ℓ hℓ
        simp only [Finset.mem_union] at hℓ
        rcases hℓ with h | h
        · have := hr' h; simpa [S] using this
        · have := hr h; simpa [S] using this
      · intro ℓ hℓ; simpa using hℓ
    · have e : c - 2 * (c / 2) = 0 := by omega
      rw [if_neg (by rw [e]; simp)]
      refine spec_skip ?_
      intro r hr
      refine ⟨rfl, fun a _ => rfl, fun h => absurd h hodd, ?_, by simp, by simp, by simp⟩
      intro ℓ hℓ
      simp only [Finset.union_empty] at hℓ
      have := hr hℓ; simpa [S] using this
  obtain ⟨o2, h2, hq⟩ := hsp
  exact ⟨o2, h2, hq⟩

private theorem succ_not_region {x l j k a : ℕ} (hx : x < n) (hl : l < n) (hj1 : j + 1 < n) (hk : k < n)
    (ha : (∃ j' ≤ j, ∃ i < n, a = treeAddr n x l j' i) ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
      (cutBase n ≤ a ∧ a < roundsBase n)) : a ≠ treeAddr n x l (j + 1) k := by
  rintro rfl
  have hg := treeAddr_ge (n := n) x l (j + 1) k
  have ht := treeAddr_lt hx hl hj1 hk
  rcases ha with ⟨j', hj', i, hi, he⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · have := (treeAddr_inj hl hj1 hk hl (by omega) hi he).2.2.1; omega
  · have := table_lt_treeBase (n := n); omega
  · omega

private theorem tree_cell {x l j i : ℕ} (hj : j < n) (hi : i < n) :
    Loc.word (treeAddr n x l j i) ∈ treeCells n x l := ⟨j, hj, i, hi, rfl⟩

private theorem loop_step (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (j : ℕ)
    (hσ : IsReady n σ) (hL : L ≠ []) (hnd : L.Nodup) (hl : l + L.length ≤ n)
    (hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    (hjC : j < Nat.clog 2 L.length) (hT : TreeUpTo σ.mem x l L j)
    (IH : ∀ σ' : Store ℝ, IsReady n σ' →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ'.mem (tableAddr n u v) = (p : ℤ) ∧
        cutBase n ≤ p ∧ p + n ≤ roundsBase n) → TreeUpTo σ'.mem x l L (j + 1) →
      ∃ o, Halts (machine P) algorithms pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), ((j + 1 : ℕ) : ℤ), (roundSize L.length (j + 1) : ℤ)] σ' o ∧
        LoopPost n σ' x l L (j + 1) 20 o) :
    ∃ o, Halts (machine P) algorithms pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      LoopPost n σ x l L j 20 o := by
  have hs : 1 ≤ L.length := List.length_pos_of_ne_nil hL
  have hn : 1 ≤ n := by omega
  have hCn : Nat.clog 2 L.length < n := clog_lt_of_le (by omega) hn
  have hnW := n_le_W P
  have hx := x.2
  have hl' : l < n := by omega
  have hj1 : j + 1 < n := by omega
  have hc1 : 1 < roundSize L.length j := one_lt_roundSize hs hjC
  have hcL : roundSize L.length j ≤ L.length := roundSize_le_self _ _
  set c := roundSize L.length j with hcdef
  have hnode : ∀ k, ∃ u v : Fin n, ∃ p : ℕ, k < c / 2 →
      σ.mem (treeAddr n x l j (2 * k)) = ((u : ℕ) : ℤ) ∧
      σ.mem (treeAddr n x l j (2 * k + 1)) = ((v : ℕ) : ℤ) ∧
      σ.mem (tableAddr n u v) = (p : ℤ) ∧ cutBase n ≤ p ∧ p + n ≤ roundsBase n ∧
      u ∈ L ∧ v ∈ L ∧ u ≠ v := by
    intro k
    by_cases hk : k < c / 2
    · obtain ⟨u, hu, hue⟩ := tree_entry_mem hT hjC.le (j := j) (i := 2 * k) le_rfl (by omega)
      obtain ⟨v, hv, hve⟩ := tree_entry_mem hT hjC.le (j := j) (i := 2 * k + 1) le_rfl (by omega)
      have hne : u ≠ v := by
        intro huv
        have := tree_entries_ne hT hjC.le hnd (j := j) (i := 2 * k) (i' := 2 * k + 1) le_rfl
          (by omega) (by omega) (by omega)
        rw [hue, hve, huv] at this; exact this rfl
      obtain ⟨p, hp, hp1, hp2⟩ := hptr u hu v hv hne
      exact ⟨u, v, p, fun _ => ⟨hue, hve, hp, hp1, hp2, hu, hv, hne⟩⟩
    · exact ⟨x, x, 0, fun h => absurd h hk⟩
  choose U V Pp hUVP using hnode
  have hth : ∀ k, ∃ o, k < c / 2 →
      Runs (machine P) algorithms (.call pPruneNode [.var 0, .var 1, .var 2, .var 4]) σ
        (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4 (k : ℤ)) o ∧
      o.store = { σ with mem := Function.update σ.mem (treeAddr n x l (j + 1) k) (survivor σ.mem (Pp k) x (U k) (V k)) } ∧
      o.reads ⊆ pruneNodeReads n x l j k (U k) (V k) (Pp k) ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) k)} ∧ o.work ≤ 11 ∧ o.depth ≤ 11 := by
    intro k
    by_cases hk : k < c / 2
    · obtain ⟨h1, h2, h3, -, h5, -⟩ := hUVP k hk
      obtain ⟨o, ho⟩ := thread P σ x l j c k (U k) (V k) (Pp k) hσ hl' hj1 (by omega) (U k).2
        (V k).2 h1 h2 h3 h5
      exact ⟨o, fun _ => ho⟩
    · exact ⟨⟨σ, fun _ => 0, ∅, ∅, 0, 0⟩, fun h => absurd h hk⟩
  choose g hg using hth
  have hcomp : ((List.range (c / 2)).map g).Pairwise Compatible := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := c / 2))
    intro a b ha hb hab
    rw [List.mem_range] at ha hb
    obtain ⟨-, -, hra, hwa, -, -⟩ := hg a ha
    obtain ⟨-, -, hrb, hwb, -, -⟩ := hg b hb
    obtain ⟨-, -, -, hpa, -, -, -, -⟩ := hUVP a ha
    obtain ⟨-, -, -, hpb, -, -, -, -⟩ := hUVP b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hwa, hwb, Finset.disjoint_singleton]
      intro h; simp only [Loc.word.injEq] at h
      exact hab (treeAddr_inj hl' hj1 (by omega) hl' hj1 (by omega) h).2.2.2
    · rw [hwa, Finset.disjoint_singleton_left]
      exact fun h => tree_new_notin hab hx hl' hj1 (by omega) (by omega) (U b).2 (V b).2 hpb (hrb h)
    · rw [hwb, Finset.disjoint_singleton_right]
      exact fun h => tree_new_notin (Ne.symm hab) hx hl' hj1 (by omega) (by omega) (U a).2 (V a).2
        hpa (hra h)
  set vars := frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)] with hvars
  set outs := (List.range (c / 2)).map g with houts
  have hsp1 := spec_parFor0 (M := machine P) (Pg := algorithms) (σ := σ) (vars := vars) (S := ∅)
    (Q := fun o => o = parOutcome σ vars ∅ outs) (i := 4)
    (body := .call pPruneNode [.var 0, .var 1, .var 2, .var 4])
    evalTo_zero (evalTo_natDiv (evalTo_natVar (i := 3) rfl (by omega))
      (evalTo_natConst 2 (by omega)) (by omega)) g (fun k hk => (hg k hk).1) hcomp
    (fun r hr => by rw [Finset.subset_empty.1 hr])
  obtain ⟨o1, hr1, ho1⟩ := hsp1
  have hdisj := compatible_pairwise_disjoint hcomp
  have hgmem : ∀ k < c / 2, g k ∈ outs := fun k hk => List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hwrites : ∀ o ∈ outs, ∀ ℓ ∈ o.writes, ∃ k < c / 2,
      ℓ = Loc.word (treeAddr n x l (j + 1) k) := by
    intro o ho ℓ hℓ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hk
    rw [(hg k hk).2.2.2.1] at hℓ
    exact ⟨k, hk, by simpa using hℓ⟩
  have hreads : ∀ o ∈ outs, ∀ ℓ ∈ o.reads, ∃ k < c / 2,
      ℓ ∈ pruneNodeReads n x l j k (U k) (V k) (Pp k) := by
    intro o ho ℓ hℓ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hk
    exact ⟨k, hk, (hg k hk).2.2.1 hℓ⟩
  have hnew1 : ∀ k < c / 2, o1.store.mem (treeAddr n x l (j + 1) k) =
      survivor σ.mem (Pp k) x (U k) (V k) := by
    intro k hk
    rw [ho1]
    show (parStore σ outs).mem _ = _
    rw [parStore_mem_of _ outs σ hdisj (g k) (hgmem k hk) (by rw [(hg k hk).2.2.2.1]; simp),
      (hg k hk).2.1]
    simp
  have hold1 : ∀ a, (∀ k < c / 2, a ≠ treeAddr n x l (j + 1) k) → o1.store.mem a = σ.mem a := by
    intro a ha
    rw [ho1]
    refine parStore_mem_not a outs σ (fun o ho h => ?_)
    obtain ⟨k, hk, e⟩ := hwrites o ho _ h
    exact ha k hk (by simpa using e)
  have h0ne : ∀ k, (0 : ℕ) ≠ treeAddr n x l (j + 1) k := by
    intro k; have := treeAddr_ge (n := n) x l (j + 1) k; unfold treeBase at this; omega
  have hw1 : ∀ ℓ ∈ o1.writes, ∃ k < c / 2, ℓ = Loc.word (treeAddr n x l (j + 1) k) := by
    intro ℓ h
    rw [ho1] at h
    rcases (mem_foldl_union Outcome.writes ℓ outs ∅).1 h with h | ⟨o, ho, h⟩
    · simp at h
    · exact hwrites o ho ℓ h
  have hrd1 : ∀ ℓ ∈ o1.reads, ∃ k < c / 2, ℓ ∈ pruneNodeReads n x l j k (U k) (V k) (Pp k) := by
    intro ℓ h
    rw [ho1] at h
    rcases (mem_foldl_union Outcome.reads ℓ outs ∅).1 h with h | ⟨o, ho, h⟩
    · simp at h
    · exact hreads o ho ℓ h
  have hready1 : IsReady n o1.store := ready_of_runs hσ hr1 (fun h => by
    obtain ⟨k, -, e⟩ := hw1 _ h; simp at e; exact h0ne k e)
  have hv1 : o1.vars = vars := by rw [ho1]; rfl
  have hwk1 : o1.work ≤ 11 * (c / 2) + 1 := by
    rw [ho1]
    show (outs.map Outcome.work).sum + 1 ≤ _
    have := List.sum_le_card_nsmul (outs.map Outcome.work) 11 (fun w hw => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
      exact (hg k (List.mem_range.1 hk)).2.2.2.2.1)
    rw [List.length_map, List.length_map, List.length_range, smul_eq_mul] at this; omega
  have hdp1 : o1.depth ≤ 12 := by
    rw [ho1]
    show (outs.map Outcome.depth).foldr max 0 + 1 ≤ _
    have := foldr_max_le (l := outs.map Outcome.depth) (D := 11) (fun w hw => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
      exact (hg k (List.mem_range.1 hk)).2.2.2.2.2)
    omega
  obtain ⟨o2, hr2, hv2, hold2, hodd2, hrd2, hwr2, hwk2, hdp2⟩ :=
    step2 P o1.store x l j c hready1 hl' hj1 (by omega) (by omega)
  have hready2 : IsReady n o2.store := ready_of_runs hready1 hr2 (fun h => by
    have := hwr2 _ h; simp at this; exact h0ne _ this)
  have hreg : ∀ a, ((∃ j' ≤ j, ∃ i < n, a = treeAddr n x l j' i) ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
      (cutBase n ≤ a ∧ a < roundsBase n)) → o2.store.mem a = σ.mem a := fun a ha => by
    rw [hold2 a (succ_not_region hx hl' hj1 (by omega) ha),
      hold1 a (fun k hk => succ_not_region hx hl' hj1 (by omega) ha)]
  have htab : ∀ u v : Fin n, o2.store.mem (tableAddr n u v) = σ.mem (tableAddr n u v) :=
    fun u v => hreg _ (Or.inr (Or.inl ⟨one_le_tableAddr _ _, tableAddr_lt u.2 v.2⟩))
  have hptr2 : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, o2.store.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n := fun u hu v hv huv => by
    rw [htab]; exact hptr u hu v hv huv
  have hT2 : TreeUpTo o2.store.mem x l L (j + 1) := by
    refine extend hT hjC hnd hl hptr hreg ?_ ?_
    · intro i hi u v p h1 h2 h3
      have hi' : i < c / 2 := by omega
      obtain ⟨e1, e2, e3, -⟩ := hUVP i hi'
      have hu : U i = u := Fin.ext (by have := e1.symm.trans h1; exact_mod_cast this)
      have hv : V i = v := Fin.ext (by have := e2.symm.trans h2; exact_mod_cast this)
      rw [hu, hv] at e3
      have hp : Pp i = p := by have := e3.symm.trans h3; exact_mod_cast this
      have hne : treeAddr n x l (j + 1) i ≠ treeAddr n x l (j + 1) (c / 2) := by
        intro h; have := (treeAddr_inj hl' hj1 (by omega) hl' hj1 (by omega) h).2.2.2; omega
      rw [hold2 _ hne, hnew1 i hi', hu, hv, hp]
    · intro h1 h2
      rw [hodd2 h1, hold1 _ (fun k hk h => by
        have := (treeAddr_inj hl' (by omega) (by omega) hl' hj1 (by omega) h).2.2.1; omega)]
  obtain ⟨o3, hh3, hT3, hR3, hW3, hRd3, hwk3, hdp3⟩ := IH o2.store hready2 hptr2 hT2
  have hn1W : n + 1 ≤ (machine P).wordMax := by
    have := roundsBase_le_W P; have := cutBase_le_roundsBase (n := n)
    have := treeBase_le_cutBase (n := n); have := table_lt_treeBase (n := n); omega
  apply spec_of_halts (body := pruneLoopBody) rfl
  simp only [pruneLoopBody, block]
  refine spec_ite (S := ∅) (evalTo_le (evalTo_natVar (i := 3) rfl (by omega))
    (evalTo_natConst 1 (by omega))) ?_
  rw [if_neg (by simp; omega)]
  refine spec_seq (spec_of_runs hr1 ?_)
  rw [hv1]
  refine spec_seq (spec_of_runs hr2 ?_)
  rw [hv2]
  refine spec_call_halts (S := ∅) (evalListTo_cons (evalTo_natVar (i := 0) rfl (by omega))
    (evalListTo_cons (evalTo_natVar (i := 1) rfl (by omega))
      (evalListTo_cons (evalTo_natAdd (x := j) (y := 1) (evalTo_natVar (i := 2) rfl (by omega))
        (evalTo_natConst 1 (by omega)) (by omega))
        (evalListTo_cons (evalTo_natDiv (y := 2) (evalTo_natAdd (x := c) (y := 1)
          (evalTo_natVar (i := 3) rfl (by omega))
          (evalTo_natConst 1 (by omega)) (by omega)) (evalTo_natConst 2 (by omega)) (by omega))
          evalListTo_nil)))) (Q' := fun o => o = o3) ⟨o3, hh3, rfl⟩ ?_
  rintro o rfl r hr r' hr'
  have hr0 : r = ∅ := Finset.subset_empty.1 hr
  have hr0' : r' = ∅ := Finset.subset_empty.1 hr'
  subst hr0 hr0'
  refine ⟨hT3, hR3, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    dsimp only at hℓ
    simp only [Finset.mem_union] at hℓ
    rcases hℓ with h | h | h
    · obtain ⟨k, hk, rfl⟩ := hw1 ℓ h; left; exact tree_cell hj1 (by omega)
    · rw [hwr2 ℓ h]; left; exact tree_cell hj1 (by omega)
    · exact hW3 ℓ h
  · intro ℓ hℓ
    dsimp only at hℓ
    simp only [Finset.mem_union, Finset.empty_union] at hℓ
    rcases hℓ with h | h | h
    · obtain ⟨k, hk, h⟩ := hrd1 ℓ h
      obtain ⟨-, -, -, hp1, hp2, hu, hv, huv⟩ := hUVP k hk
      have hpu := hUVP k hk
      simp only [pruneNodeReads, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h | h | h
      · left; exact h
      · right; left; rw [h]; exact tree_cell (by omega) (by omega)
      · right; left; rw [h]; exact tree_cell (by omega) (by omega)
      · right; right; left; exact ⟨U k, by simpa using hu, V k, by simpa using hv, h⟩
      · right; right; right
        refine ⟨U k, by simpa using hu, V k, by simpa using hv, huv, x, x.2, ?_⟩
        rw [h, hpu.2.2.1]; simp
      · right; right; right
        refine ⟨U k, by simpa using hu, V k, by simpa using hv, huv, U k, (U k).2, ?_⟩
        rw [h, hpu.2.2.1]; simp
      · right; left; rw [h]; exact tree_cell hj1 (by omega)
    · rcases hrd2 ℓ h with h | h
      · left; exact h
      · right; left; rw [h]; exact tree_cell (by omega) (by omega)
    · rcases hRd3 ℓ h with h | h | h | ⟨u, hu, v, hv, huv, w, hw, e⟩
      · left; exact h
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right
        exact ⟨u, hu, v, hv, huv, w, hw, by rw [e, htab]⟩
  · dsimp only
    have e1 : roundSize L.length (j + 1) = (roundSize L.length j + 1) / 2 := rfl
    have e0 : c = roundSize L.length j := rfl
    rw [e1, ← e0] at hwk3
    show o1.work + (o2.work + (o.work + 1)) + 1 ≤ 20 * c
    rcases (show c = 2 * (c / 2) ∧ (c + 1) / 2 = c / 2 ∨ c = 2 * (c / 2) + 1 ∧ (c + 1) / 2 = c / 2 + 1
      by omega) with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [q2] at hwk3
      generalize c / 2 = q at q1 hwk1 hwk3
      omega
    · rw [q2] at hwk3
      generalize c / 2 = q at q1 hwk1 hwk3
      omega
  · dsimp only
    have e2 : Nat.clog 2 L.length - (j + 1) + 1 = Nat.clog 2 L.length - j := by omega
    rw [e2] at hdp3
    have e3 : Nat.clog 2 L.length - j + 1 = (Nat.clog 2 L.length - j) + 1 := rfl
    nlinarith

private theorem loop_all (P : Oracle ℝ n) (x : Fin n) (l : ℕ) (L : List (Fin n))
    (hL : L ≠ []) (hnd : L.Nodup) (hl : l + L.length ≤ n) :
    ∀ k, ∀ (σ : Store ℝ) (j : ℕ), Nat.clog 2 L.length - j = k → j ≤ Nat.clog 2 L.length →
      IsReady n σ →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
        cutBase n ≤ p ∧ p + n ≤ roundsBase n) → TreeUpTo σ.mem x l L j →
      ∃ o, Halts (machine P) algorithms pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
        LoopPost n σ x l L j 20 o := by
  intro k
  induction k with
  | zero =>
    intro σ j hk hj hσ hptr hT
    exact loop_base P σ x l L j hσ hL hnd hl hptr (by omega) hT
  | succ k ih =>
    intro σ j hk hj hσ hptr hT
    exact loop_step P σ x l L j hσ hL hnd hl hptr (by omega) hT
      (fun σ' h1 h2 h3 => ih σ' (j + 1) (by omega) (by omega) h1 h2 h3)

end PLB

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ)
    (L : List (Fin n)) (j : ℕ),
    IsReady n σ → L ≠ [] → L.Nodup → l + L.length ≤ n → x ∉ L →
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    j ≤ Nat.clog 2 L.length → TreeUpTo σ.mem x l L j →
    ∃ o, Halts (machine P) algorithms Prog.pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      TreeUpTo o.store.mem x l L (Nat.clog 2 L.length) ∧
      o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l)) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n L.toFinset L.toFinset ∨ ℓ ∈ ptrCells n σ.mem L.toFinset) ∧
      o.work ≤ c * roundSize L.length j ∧ o.depth ≤ c * (Nat.clog 2 L.length - j + 1) := by
  refine ⟨20, fun n P σ x l L j hσ hL hnd hl _ hptr hj hT => ?_⟩
  obtain ⟨o, h, hp⟩ := PLB.loop_all P x l L hL hnd hl _ σ j rfl hj hσ hptr hT
  exact ⟨o, h, hp⟩
