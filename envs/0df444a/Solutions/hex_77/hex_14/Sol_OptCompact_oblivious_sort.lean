-- Prove2me | solution 1 for OptCompact.oblivious_sort
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T21:59:56.313567+00:00
-- url     : https://prove2.me/submissions/c340cf6f-f631-46f2-8e66-6fa14137d220

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas

/-! Reusable circuit-composition library for `OblivCircuit`. -/

namespace OptCompactLib

open OblivCircuit

section Basic

variable {W : Type}

/-- Deterministic run: every gate applied with random value `0`. -/
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)

theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _

theorem runD_nil (mem : ℕ → W) : runD ([] : Circuit W) mem = mem := rfl

theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _

theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h

/-- Concatenation of a list of circuits. -/
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten

theorem runD_seqC : ∀ (cs : List (Circuit W)) mem,
    runD (seqC cs) mem = cs.foldl (fun m c => runD c m) mem
  | [], _ => rfl
  | c :: cs, mem => by
    simp only [seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append]; exact runD_seqC cs _

theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl

theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this

end Basic

/-! ## Gates from local memory transformations -/

section GateOf

variable {W : Type} [Inhabited W]

/-- Restrict a memory to the cells in `L` (default elsewhere). -/
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default

/-- A deterministic gate touching exactly the (distinct) cells `L`, which writes to `x ∈ L` the
value `G (mem restricted to L) x`. -/
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)

theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]

/-- A one-gate circuit. -/
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]

theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]

theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]

theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl

theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK

/-- If `G` reads only cells of `L`, the restriction is invisible. -/
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl

/-! ### Conditional swap of two cells -/

/-- Conditionally swap cells `a` and `b`, if `P` holds of the contents of the cells `ctrl`. -/
noncomputable def cswapG (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ) :
    (ℕ → W) → (ℕ → W) := fun mem x =>
  if P (ctrl.map mem) then (if x = a then mem b else if x = b then mem a else mem x) else mem x

theorem cswapG_reads (L ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) (x : ℕ) (hx : x ∈ L) :
    cswapG ctrl P a b (restrictL L mem) x = cswapG ctrl P a b mem x := by
  have hmap : ctrl.map (restrictL L mem) = ctrl.map mem := by
    apply List.map_congr_left; intro c hcm; simp [restrictL, hc c hcm]
  unfold cswapG; rw [hmap]
  simp only [restrictL, ha, hb, hx, if_true]

/-- One-gate conditional swap circuit on cells `L ⊇ ctrl ∪ {a, b}`. -/
noncomputable def cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool)
    (a b : ℕ) : Circuit W := opC L hL (cswapG ctrl P a b)

theorem runD_cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) :
    runD (cswapC L hL ctrl P a b) mem = cswapG ctrl P a b mem := by
  unfold cswapC
  rw [runD_opC_of_reads L hL _ (fun m x hx => cswapG_reads L ctrl P a b hc ha hb m x hx)]
  funext x; split_ifs with hx
  · rfl
  · unfold cswapG
    have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ b := fun h => hx (h ▸ hb)
    simp [h1, h2]

end GateOf

end OptCompactLib

/-! Record layer: memories viewed as arrays of `s`-word records, and conditional record swaps. -/

namespace OptCompactLib

open OblivCircuit

instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩

section Layout

variable {W : Type}

/-- Memory laid out from a record-indexed memory `M : ℕ → Fin s → W`. -/
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩

/-- Record-indexed view of a memory. -/
def unlay (s : ℕ) (mem : ℕ → W) : ℕ → Fin s → W := fun r j => mem (s * r + j)

theorem lay_apply {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (r : ℕ) (j : Fin s) :
    lay hs M (s * r + j) = M r j := by
  unfold lay
  have h1 : (s * r + j) / s = r := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  have h2 : (s * r + j) % s = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  congr 1
  · exact Fin.ext h2

theorem lay_unlay {s : ℕ} (hs : 0 < s) (mem : ℕ → W) : lay hs (unlay s mem) = mem := by
  funext a; unfold lay unlay; simp only; rw [Nat.div_add_mod]

theorem unlay_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : unlay s (lay hs M) = M := by
  funext r j; unfold unlay; exact lay_apply hs M r j

theorem lay_inj {s : ℕ} (hs : 0 < s) {M M' : ℕ → Fin s → W} (h : lay hs M = lay hs M') :
    M = M' := by
  rw [← unlay_lay hs M, ← unlay_lay hs M', h]

/-- Extend an array of `n` records by zero records. -/
def extZ {w s n : ℕ} (x : Fin n → Rec w s) : ℕ → Rec w s := fun r =>
  if h : r < n then x ⟨r, h⟩ else fun _ => Word.zero w

theorem loadRecs_eq_lay {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    loadRecs x = lay hs (extZ x) := by
  funext a
  unfold loadRecs lay extZ
  by_cases h : a < s * n
  · have h' : a / s < n := (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact h)
    rw [dif_pos h, dif_pos h']
  · have h' : ¬ a / s < n := by
      intro h'; apply h
      have := Nat.div_add_mod a s
      have : a % s < s := Nat.mod_lt _ hs
      nlinarith
    rw [dif_neg h, dif_neg h']

theorem readRecs_lay {w s : ℕ} (hs : 0 < s) (n : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n 0 (lay hs M) = fun i : Fin n => M i := by
  funext i j; unfold readRecs; rw [Nat.zero_add]; exact lay_apply hs M i j

theorem readRecs_lay_base {w s : ℕ} (hs : 0 < s) (n b : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n (s * b) (lay hs M) = fun i : Fin n => M (b + i) := by
  funext i j; unfold readRecs
  rw [show s * b + s * (i : ℕ) + (j : ℕ) = s * (b + i) + j by ring]; exact lay_apply hs M _ j

theorem readRecs_loadRecs {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    readRecs w s n 0 (loadRecs x) = x := by
  rw [loadRecs_eq_lay hs, readRecs_lay]; funext i; simp [extZ, i.2]

end Layout

section Swap

variable {W : Type}

theorem divmod_rec {s : ℕ} (hs : 0 < s) (r : ℕ) (j : Fin s) :
    (s * r + j) / s = r ∧ (s * r + j) % s = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

/-- Swap the contents of cells `a` and `b`. -/
def swapCells (a b : ℕ) (mem : ℕ → W) : ℕ → W := fun x =>
  if x = a then mem b else if x = b then mem a else mem x

/-- Swap word `j` of records `i` and `k`. -/
def swapWord {s : ℕ} (i k : ℕ) (j : Fin s) (M : ℕ → Fin s → W) : ℕ → Fin s → W := fun r j' =>
  if j' = j ∧ r = i then M k j else if j' = j ∧ r = k then M i j else M r j'

theorem swapCells_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (i k : ℕ) (hik : i ≠ k)
    (j : Fin s) : swapCells (s * i + j) (s * k + j) (lay hs M) = lay hs (swapWord i k j M) := by
  rw [← lay_unlay hs (swapCells (s * i + j) (s * k + j) (lay hs M))]
  congr 1
  funext r j'
  unfold unlay swapCells swapWord
  have key : ∀ r' (j'' : Fin s), s * r + j' = s * r' + j'' ↔ r = r' ∧ j' = j'' := by
    intro r' j''
    constructor
    · intro h
      have h1 : (s * r + j') / s = (s * r' + j'') / s := by rw [h]
      have h2 : (s * r + j') % s = (s * r' + j'') % s := by rw [h]
      rw [(divmod_rec hs r j').1, (divmod_rec hs r' j'').1] at h1
      rw [(divmod_rec hs r j').2, (divmod_rec hs r' j'').2] at h2
      exact ⟨by omega, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 : r = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [lay_apply, if_true, and_self]
  · by_cases h2 : r = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ (s * r + j' = s * i + j') := fun h => hik ((key i j').1 h).1.symm
      simp only [this, if_false, lay_apply, if_true, and_self]
      simp [hik.symm]
    · have e1 : ¬ (s * r + j' = s * i + j) := fun h => h1 ((key i j).1 h)
      have e2 : ¬ (s * r + j' = s * k + j) := fun h => h2 ((key k j).1 h)
      rw [if_neg e1, if_neg e2, lay_apply]
      rw [if_neg (fun h => h1 ⟨h.2, h.1⟩), if_neg (fun h => h2 ⟨h.2, h.1⟩)]

/-- Swap all words in `js` of records `i` and `k`. -/
def swapWords {s : ℕ} (i k : ℕ) (js : List (Fin s)) (M : ℕ → Fin s → W) : ℕ → Fin s → W :=
  js.foldl (fun M j => swapWord i k j M) M

theorem swapWords_apply {s : ℕ} (i k : ℕ) (hik : i ≠ k) :
    ∀ (js : List (Fin s)), js.Nodup → ∀ (M : ℕ → Fin s → W) r j',
    swapWords i k js M r j' =
      if j' ∈ js ∧ r = i then M k j' else if j' ∈ js ∧ r = k then M i j' else M r j'
  | [], _, M, r, j' => by simp [swapWords]
  | j :: js, hnd, M, r, j' => by
    have hj : j ∉ js := (List.nodup_cons.1 hnd).1
    have ih := swapWords_apply i k hik js (List.nodup_cons.1 hnd).2
    show swapWords i k js (swapWord i k j M) r j' = _
    rw [ih]
    unfold swapWord
    by_cases hj' : j' = j
    · subst hj'; simp [hj]
    · by_cases hm : j' ∈ js <;> by_cases hr : r = i <;> by_cases hr2 : r = k <;>
        simp_all [Ne.symm hik]

theorem swapWords_all {s : ℕ} (i k : ℕ) (hik : i ≠ k) (js : List (Fin s)) (hnd : js.Nodup)
    (hall : ∀ j, j ∈ js) (M : ℕ → Fin s → W) :
    swapWords i k js M = M ∘ Equiv.swap i k := by
  funext r j'
  rw [swapWords_apply i k hik js hnd]
  simp only [hall, true_and, Function.comp]
  by_cases hr : r = i
  · subst hr; simp
  · by_cases hr2 : r = k
    · subst hr2; simp [hr]
    · rw [Equiv.swap_apply_of_ne_of_ne hr hr2]; simp [hr, hr2]

end Swap

/-! ## Conditional record swap circuit -/

section RecSwap

variable {w : ℕ}

/-- Predicate on the first two control words. -/
def pred2 (P : Word w → Word w → Bool) : List (Word w) → Bool := fun l =>
  P (l.getD 0 default) (l.getD 1 default)

/-- Cells of the gate swapping word `j` of records `i`, `k` (controlled by their headers). -/
def cellsJ (s i k j : ℕ) : List ℕ :=
  if j = 0 then [s * i, s * k] else [s * i, s * k, s * i + j, s * k + j]

theorem cellsJ_nodup {s i k j : ℕ} (hik : i ≠ k) (hj : j < s) : (cellsJ s i k j).Nodup := by
  unfold cellsJ
  have hs : 0 < s := by omega
  have hne : s * i ≠ s * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hs h)
  split_ifs with h0
  · simp [hne]
  · have a1 : s * i ≠ s * i + j := by omega
    have a2 : s * i ≠ s * k + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a3 : s * k ≠ s * i + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a4 : s * k ≠ s * k + j := by omega
    have a5 : s * i + j ≠ s * k + j := by omega
    simp [hne, a1, a2, a3, a4, a5, h0]

/-- Gate circuit conditionally swapping word `j` of records `i` and `k`. -/
noncomputable def wordSwapC (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) : Circuit (Word w) :=
  if h : i ≠ k ∧ j < s then
    cswapC (cellsJ s i k j) (cellsJ_nodup h.1 h.2) [s * i, s * k] (pred2 P) (s * i + j) (s * k + j)
  else []

/-- Conditional swap of records `i` and `k` (all `s` words), if `P (hdr i) (hdr k)`; the header
is swapped last. -/
noncomputable def recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) : Circuit (Word w) :=
  seqC ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC s i k P j.val))

theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]

theorem cost_wordSwapC_le' (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := cost_wordSwapC_le s i k P j

theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith

theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil

theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _

theorem runD_wordSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (j : Fin s) (M : ℕ → Rec w s) :
    runD (wordSwapC s i k P j) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWord i k j M else M) := by
  unfold wordSwapC
  rw [dif_pos ⟨hik, j.2⟩]
  rw [runD_cswapC]
  · unfold cswapG
    have hc : ([s * i, s * k].map (lay hs M)) = [M i ⟨0, hs⟩, M k ⟨0, hs⟩] := by
      simp only [List.map_cons, List.map_nil]
      have e1 := lay_apply hs M i ⟨0, hs⟩; have e2 := lay_apply hs M k ⟨0, hs⟩
      simp only [Nat.add_zero] at e1 e2; rw [e1, e2]
    rw [hc]
    simp only [pred2, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs with hP
    · rw [← swapCells_lay hs M i k hik j]; rfl
    · rfl
  · intro c hc; unfold cellsJ; split_ifs <;> simp at hc ⊢ <;> omega
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]

theorem runD_recSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (M : ℕ → Rec w s) :
    runD (recSwapC s i k P) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then M ∘ Equiv.swap i k else M) := by
  have gen : ∀ (js : List (Fin s)), js.Nodup → (∀ j ∈ js.dropLast, j.val ≠ 0) →
      ∀ M : ℕ → Rec w s,
      runD (seqC (js.map (fun j : Fin s => wordSwapC s i k P j.val))) (lay hs M) =
        lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWords i k js M else M) := by
    intro js
    induction js with
    | nil => intro _ _ M; split_ifs <;> rfl
    | cons j js ih =>
      intro hnd hnz M
      simp only [List.map_cons, seqC, List.flatten_cons]
      rw [runD_append]
      rw [runD_wordSwapC hs i k hik P j M]
      have ih' := ih (List.nodup_cons.1 hnd).2
      by_cases hP : P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩)
      · rw [if_pos hP]
        cases js with
        | nil =>
          simp only [List.map_nil]
          show lay hs (swapWord i k j M) = _
          rw [if_pos hP]; rfl
        | cons j2 js2 =>
          have hj0 : j.val ≠ 0 := hnz j (by simp)
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' (swapWord i k j M)
          unfold seqC at this; rw [this]
          have h0 : ∀ r, swapWord i k j M r ⟨0, hs⟩ = M r ⟨0, hs⟩ := by
            intro r; unfold swapWord
            have : (⟨0, hs⟩ : Fin s) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp [this]
          rw [h0, h0, if_pos hP, if_pos hP]
          rfl
      · rw [if_neg hP]
        cases js with
        | nil => simp only [List.map_nil]; rw [if_neg hP]; rfl
        | cons j2 js2 =>
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' M
          unfold seqC at this; rw [this, if_neg hP, if_neg hP]
  unfold recSwapC
  rw [gen (List.finRange s).reverse (List.nodup_reverse.2 (List.nodup_finRange s))]
  · split_ifs with hP
    · congr 1
      exact swapWords_all i k hik _ (List.nodup_reverse.2 (List.nodup_finRange s))
        (fun j => by simp) M
    · rfl
  · intro j hj
    rw [List.dropLast_reverse] at hj
    simp only [List.mem_reverse] at hj
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [List.finRange_succ, List.tail_cons] at hj
    simp only [List.mem_map] at hj
    obtain ⟨a, -, rfl⟩ := hj
    simp

end RecSwap

end OptCompactLib

/-! Oblivious sorting of records from Girving's AKS network (Theorem 4.1). -/

namespace OptCompactLib

open OblivCircuit OptCompact

section SortNet

variable {w s n : ℕ}

theorem extZ_swap (x : Fin n → Rec w s) (a b : Fin n) :
    extZ x ∘ Equiv.swap (a : ℕ) (b : ℕ) = extZ (x ∘ Equiv.swap a b) := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extZ, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extZ, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extZ
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin n) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin n) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl

/-- The record-level action of a comparator: swap records `i < j` if `key j < key i`. -/
def recAct (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    Fin n → Rec w s :=
  if key (header hs (y c.j)) < key (header hs (y c.i)) then y ∘ Equiv.swap c.i c.j else y

/-- Circuit of one comparator. -/
noncomputable def compC (s : ℕ) (key : Word w → ℕ) (c : Comparator n) : Circuit (Word w) :=
  recSwapC s c.i c.j (fun a b => decide (key b < key a))

theorem runD_compC (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    runD (compC s key c) (lay hs (extZ y)) = lay hs (extZ (recAct hs key c y)) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extZ y c.i = y c.i := by simp [extZ]
  have e2 : extZ y c.j = y c.j := by simp [extZ]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extZ_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl

/-- Circuit of a list of comparators. -/
noncomputable def netC (s : ℕ) (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit (Word w) := seqC (cs.map (compC s key))

theorem runD_netC (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    runD (netC s key cs) (lay hs (extZ y)) =
      lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) y))
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC]
    exact runD_netC hs key cs _

/-- The transposition performed by one comparator on a key vector. -/
def tauOf (c : Comparator n) (k : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if k c.j < k c.i then Equiv.swap c.i c.j else 1

/-- The permutation performed by a list of comparators on a key vector. -/
def permOf : List (Comparator n) → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | [], _ => 1
  | c :: cs, k => tauOf c k * permOf cs (k ∘ tauOf c k)

theorem fold_recAct_eq (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    cs.foldl (fun y c => recAct hs key c y) y =
      y ∘ permOf cs (fun i => key (header hs (y i)))
  | [], y => by simp [permOf]
  | c :: cs, y => by
    simp only [List.foldl_cons, permOf]
    set k : Fin n → ℕ := fun i => key (header hs (y i)) with hk
    have hτ : recAct hs key c y = y ∘ tauOf c k := by
      unfold recAct tauOf; split_ifs <;> simp_all
    rw [hτ, fold_recAct_eq hs key cs]
    have : (fun i => key (header hs ((y ∘ ⇑(tauOf c k)) i))) = k ∘ tauOf c k := rfl
    rw [this, Equiv.Perm.coe_mul]; rfl

theorem keys_fold_recAct (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    (fun i => key (header hs ((cs.foldl (fun y c => recAct hs key c y) y) i))) =
      cs.foldl (fun acc c => c.apply acc) (fun i => key (header hs (y i)))
  | [], y => rfl
  | c :: cs, y => by
    simp only [List.foldl_cons]
    rw [keys_fold_recAct hs key cs]
    congr 1
    funext t
    unfold recAct Comparator.apply
    have hij : c.i ≠ c.j := ne_of_lt c.h
    split_ifs with h1 h2 h3 h2 h3
    · subst h2; simp [Equiv.swap_apply_left]; omega
    · subst h3; simp [Equiv.swap_apply_right]; omega
    · simp [Equiv.swap_apply_of_ne_of_ne h2 h3]
    · subst h2; simp; omega
    · subst h3; simp; omega
    · rfl

theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this

theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _

theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _

theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK

end SortNet

theorem oblivious_sort_main (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (header hs (x i))) ∧
        IsSortedBy (fun r => key (header hs r)) x (readRecs w s n 0 (c.run t (loadRecs x))) := by
  set cs := (network n).comparators
  refine ⟨netC s key cs, det_netC key cs, MaxArity.mono (arity_netC key cs) (by norm_num), ?_,
    permOf cs, ?_⟩
  · have h1 := cost_netC_le (w := w) (s := s) key cs
    have h2 := network_size_le n
    unfold ComparatorNetwork.size at h2
    calc Circuit.cost (netC s key cs) ≤ cs.length * (4 * s) := h1
      _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
      _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
        have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
        calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
            = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
          _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
          _ = _ := by ring
  · intro x t
    have hrun : (netC s key cs).run t (loadRecs x) =
        lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) x)) := by
      rw [run_eq_runD _ (det_netC key cs), loadRecs_eq_lay hs, runD_netC]
    have hread : readRecs w s n 0 ((netC s key cs).run t (loadRecs x)) =
        cs.foldl (fun y c => recAct hs key c y) x := by
      rw [hrun, readRecs_lay]; funext i; simp [extZ]
    rw [hread]
    have hfold := fold_recAct_eq hs key cs x
    refine ⟨hfold, ⟨permOf cs _, hfold⟩, ?_⟩
    have hk := keys_fold_recAct hs key cs x
    have hmono := network_sorts n ℕ (fun i => key (header hs (x i)))
    unfold ComparatorNetwork.exec at hmono
    intro a b hab
    have := hmono hab
    rw [← hk] at this
    exact this

end OptCompactLib
open OblivCircuit OptCompact

theorem solution (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (header hs (x i))) ∧
        IsSortedBy (fun r => key (header hs r)) x (readRecs w s n 0 (c.run t (loadRecs x))) :=
  OptCompactLib.oblivious_sort_main w s n hs key
