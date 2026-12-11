-- Prove2me | solution 1 for OptHT.cuckoo_ht_x
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-10T17:35:13.369088+00:00
-- url     : https://prove2.me/submissions/95a729c5-c3e1-4fa7-a2b4-75c5e9cd8c0f

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_fb.hex_11.Def_OblivHT2

set_option autoImplicit false

-- ===== Solutions.OptCompact.Circ =====
section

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

end


-- ===== Solutions.OptCompact.Rec =====
section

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

end


-- ===== Solutions.OptCompact.Sort =====
section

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

end


-- ===== Solutions.OptShuffle.Basic =====
section

/-! Circuit library: concatenation, gate frame lemmas, uprob lemmas. -/

namespace OptShuffleAux

open OblivCircuit

variable {W : Type}

/-- Tape of a concatenation. -/
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm

theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl

theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]

theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM

/-! ## Gates -/

theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]

theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)

/-! ## Probability -/

theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Unif =====
section

/-! Uniformity of composed permutations: fiber counting. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- Number of `true` entries. -/
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card

theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb

theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp

/-- Fibers of `(p, t) ↦ β p * σ (A t)` all have the size of a fiber of `A`. -/
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Samp =====
section

/-! Sequential sampling of a uniformly random bit vector with a fixed number of ones, and a
counting circuit. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- The word holding `k mod 2^w`. -/
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h

/-- The encoding of a bit used by `OptCompact.loadRecsBits`. -/
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w

theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]

theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp

theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _

theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-! ## Sampling gates -/

/-- Draw `ρ ∈ Fin (k+1)`, write the bit `ρ < r` to cell `a` (`r` = counter in cell `C`) and
decrement the counter when the bit is `1`. -/
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]

/-- Sampling gates for positions `base + j, …, base + j + k - 1`. -/
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)

/-- The bits produced by the sampling gates, with initial counter `r`. -/
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))

theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring

theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)

theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))

theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega

theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega

/-- Card of a filter on a product, as a sum over the first coordinate. -/
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Mem =====
section

/-! Memory semantics of the sampling and counting circuits. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩

theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩

theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega

theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)

theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]

/-! ## Counting gates -/

/-- Add `mark (header of record i)` to the counter in cell `C`. -/
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]

theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)

theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega

theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]

/-- Counting gates for records `j, …, j + k - 1`. -/
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)

theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring

theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)

theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg

theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Lib2 =====
section

/-! Generic lemmas: uprob under equivalences, tapes, zero gate, stabilizer decomposition. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem uprob_prod_irrel {Ω Q : Type*} [Fintype Ω] [Fintype Q] [Nonempty Q] (E : Ω → Prop) :
    uprob (fun q : Ω × Q => E q.1) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq]
  have : (univ.filter fun q : Ω × Q => E q.1) = (univ.filter E) ×ˢ (univ : Finset Q) := by
    ext q; simp
  rw [this, card_product, Fintype.card_prod, card_univ]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hQ.ne']

instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))

theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

/-! ## Zero gate -/

/-- Set cell `C` to `0`. -/
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]

theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h

/-! ## Stabilizer of a marking: decomposition into two pointwise stabilizers -/

section Stab

variable {n : ℕ} (m : Fin n → Bool)

/-- Permutations fixing every unmarked point. -/
abbrev FixF := {π : Equiv.Perm (Fin n) // ∀ i, m i = false → π i = i}
/-- Permutations fixing every marked point. -/
abbrev FixH := {π : Equiv.Perm (Fin n) // ∀ i, m i = true → π i = i}

theorem fixF_pres (π : FixF m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = false
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = true := by
      by_contra h
      have h' : m (π.1 i) = false := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

theorem fixH_pres (π : FixH m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = true
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = false := by
      by_contra h
      have h' : m (π.1 i) = true := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

/-- `(π, δ) ↦ π * δ`. -/
def stabMul (p : FixF m × FixH m) : Equiv.Perm (Fin n) := p.1.1 * p.2.1

theorem stabMul_pres (p : FixF m × FixH m) : m ∘ stabMul m p = m := by
  unfold stabMul
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, fixF_pres, fixH_pres]

theorem stabMul_inj : Function.Injective (stabMul m) := by
  rintro ⟨π, δ⟩ ⟨π', δ'⟩ h
  simp only [stabMul] at h
  have hd : ∀ i, m i = false → δ.1 i = δ'.1 i := by
    intro i hi
    have e := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
    simp only [Equiv.Perm.mul_apply] at e
    have h1 : m (δ.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ) i
    have h2 : m (δ'.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ') i
    rwa [π.2 _ h1, π'.2 _ h2] at e
  have hdd : δ = δ' := by
    apply Subtype.ext; ext i
    cases hi : m i
    · rw [hd i hi]
    · rw [δ.2 i hi, δ'.2 i hi]
  subst hdd
  have : π.1 = π'.1 := mul_right_cancel h
  rw [Subtype.ext this]

theorem stabMul_surj (ρ : Equiv.Perm (Fin n)) (hρ : m ∘ ρ = m) : ∃ p, stabMul m p = ρ := by
  have hρ' : ∀ i, m (ρ i) = m i := fun i => congrFun hρ i
  have h1 : ∀ x, (m (ρ x) = true) ↔ (m x = true) := fun x => by rw [hρ']
  have h2 : ∀ x, (m (ρ x) = false) ↔ (m x = false) := fun x => by rw [hρ']
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = true) h1)
  let δ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = false) h2)
  have hπ : ∀ i, m i = false → π i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h1 (by simp [hi])
  have hδ : ∀ i, m i = true → δ i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h2 (by simp [hi])
  refine ⟨(⟨π, hπ⟩, ⟨δ, hδ⟩), ?_⟩
  ext i
  simp only [stabMul, Equiv.Perm.mul_apply]
  cases hi : m i
  · have hdi : δ i = ρ i := Equiv.Perm.ofSubtype_subtypePerm_of_mem h2 hi
    rw [hdi, hπ _ (by rw [hρ']; exact hi)]
  · rw [hδ i hi]
    exact congrArg _ (Equiv.Perm.ofSubtype_subtypePerm_of_mem h1 hi)

end Stab

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Copy =====
section

/-! Copy and set circuits (in-place relayout of record arrays). -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- A copy instruction: source and distinct destination. -/
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}

/-- Copy cell `a` into cell `b ≠ a`. -/
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]

theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega

/-- A list of copies, executed in order. -/
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2

theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring

theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]

theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

/-- Safety: a later copy never reads or rewrites a cell written by an earlier one. -/
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1

theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]

/-! ## Setting cells to constants -/

/-- Set cell `a` to `v`. -/
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]

theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h

/-- A list of constant writes. -/
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2

theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring

theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]

theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Shift =====
section

/-! Address shifting (relocation) and frame lemmas. -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- The gate `g` with every address increased by `d`. -/
def shiftGate (g : Gate W) (d : ℕ) : Gate W where
  k := g.k
  addr := fun i => g.addr i + d
  addr_inj := fun i j h => g.addr_inj (by simpa using h)
  m := g.m
  m_pos := g.m_pos
  f := g.f

/-- The circuit `c` relocated by `d`. -/
def shiftC (c : Circuit W) (d : ℕ) : Circuit W := c.map fun g => shiftGate g d

/-- Tapes of a relocated circuit. -/
def tapeShift (d : ℕ) : (c : Circuit W) → Circuit.Tape (shiftC c d) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeShift d c)

theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]

theorem shiftC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (d : ℕ) :
    (shiftC c d).MaxArity K := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (d : ℕ) :
    (shiftC c d).MaxSample M := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_det {c : Circuit W} (h : c.Deterministic) (d : ℕ) :
    (shiftC c d).Deterministic := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftGate_apply_low (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (a : ℕ) (ha : a < d) : (shiftGate g d).apply mem ρ a = mem a := by
  apply Gate.apply_of_not_mem
  intro i; simp only [shiftGate]; omega

theorem shiftGate_apply_high (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (b : ℕ) : (shiftGate g d).apply mem ρ (b + d) = g.apply (fun b => mem (b + d)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := Gate.apply_addr (shiftGate g d) mem ρ i
    have e2 := Gate.apply_addr g (fun b => mem (b + d)) ρ i
    exact e1.trans e2.symm
  · rw [Gate.apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply Gate.apply_of_not_mem
    intro i hi
    exact h ⟨i, by simpa [shiftGate] using hi⟩

theorem run_shiftC_low (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ), a < d → Circuit.run (shiftC c d) t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) a = _
      rw [run_shiftC_low d c t _ a ha, shiftGate_apply_low g d mem ρ a ha]

theorem run_shiftC_high (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (shiftC c d) t mem (b + d)) =
      Circuit.run c (tapeShift d c t) (fun b => mem (b + d))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) (b + d)) =
        Circuit.run c (tapeShift d c t) (g.apply (fun b => mem (b + d)) ρ)
      rw [run_shiftC_high d c t]
      congr 1
      funext b
      exact shiftGate_apply_high g d mem ρ b

/-- An upper bound on every address a circuit touches. -/
def bnd (c : Circuit W) : ℕ := (c.map fun g => ∑ i, (g.addr i + 1)).sum

theorem run_frame : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ), bnd c ≤ a →
    Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      have hb : bnd (g :: c) = (∑ i, (g.addr i + 1)) + bnd c := by simp [bnd]
      rw [run_frame c t _ a (by omega)]
      apply Gate.apply_of_not_mem
      intro i hi
      have : g.addr i + 1 ≤ ∑ j, (g.addr j + 1) :=
        Finset.single_le_sum (f := fun j => g.addr j + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega

theorem run_shiftC_frame (d : ℕ) (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ) (ha : d + bnd c ≤ a) : Circuit.run (shiftC c d) t mem a = mem a := by
  have := congrFun (run_shiftC_high d c t mem) (a - d)
  rw [show a - d + d = a by omega] at this
  rw [this, run_frame c _ _ _ (by omega), show a - d + d = a by omega]

end OptShuffleAux

end


-- ===== Solutions.OblivRAMLib.CExtCore =====
section

/-! # OblivRAMLib.CExtCore — combinatorics of the sort-based Extract

Keys are natural numbers. Before the first sort, every bucket `i < n` holds one placeholder key
`2i+1` and at most one real key `2i`; the remaining keys are `≤ 2n`. After sorting (`y`), each
placeholder directly preceded by the real key of its bucket is overwritten by `2n` (`markF`).
After a second sort (`u`), position `r < n` holds the key of bucket `r`: `2r` if the bucket has
a real element, `2r+1` otherwise. -/

namespace OblivRAMLib.CExt

/-- `y` on `[0,N)` is a rearrangement of `x` on `[0,N)`. -/
def PermOn (N : ℕ) (x y : ℕ → ℕ) : Prop := ∃ σ : Equiv.Perm (Fin N), ∀ r : Fin N, y r = x (σ r)

def Ex (N : ℕ) (P : ℕ → Prop) (x : ℕ → ℕ) : Prop := ∃ r < N, P (x r)

def AtMost (N : ℕ) (P : ℕ → Prop) (x : ℕ → ℕ) : Prop :=
  ∀ r r', r < N → r' < N → P (x r) → P (x r') → r = r'

theorem PermOn.ex_iff {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) (P : ℕ → Prop) :
    Ex N P x ↔ Ex N P y := by
  obtain ⟨σ, hσ⟩ := h
  constructor
  · rintro ⟨r, hr, hP⟩
    refine ⟨(σ.symm ⟨r, hr⟩ : Fin N), (σ.symm ⟨r, hr⟩).2, ?_⟩
    rw [hσ, Equiv.apply_symm_apply]; exact hP
  · rintro ⟨r, hr, hP⟩
    refine ⟨(σ ⟨r, hr⟩ : Fin N), (σ ⟨r, hr⟩).2, ?_⟩
    have := hσ ⟨r, hr⟩; simp only at this; rw [← this]; exact hP

theorem PermOn.atMost {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) {P : ℕ → Prop}
    (hx : AtMost N P x) : AtMost N P y := by
  obtain ⟨σ, hσ⟩ := h
  intro r r' hr hr' h1 h2
  have e1 := hσ ⟨r, hr⟩; have e2 := hσ ⟨r', hr'⟩
  simp only at e1 e2
  rw [e1] at h1; rw [e2] at h2
  have := hx _ _ (σ ⟨r, hr⟩).2 (σ ⟨r', hr'⟩).2 h1 h2
  have := σ.injective (Fin.ext this)
  simpa using congrArg Fin.val this

theorem PermOn.all {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) {P : ℕ → Prop}
    (hx : ∀ r < N, P (x r)) : ∀ r < N, P (y r) := by
  obtain ⟨σ, hσ⟩ := h
  intro r hr
  have := hσ ⟨r, hr⟩; simp only at this; rw [this]; exact hx _ (σ ⟨r, hr⟩).2

/-- The mark step: a placeholder preceded by the real key of its bucket becomes `2n`. -/
def markF (n : ℕ) (y : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 0 < r ∧ y (r - 1) % 2 = 0 ∧ y (r - 1) < 2 * n ∧ y r = y (r - 1) + 1 then 2 * n else y r

/-- A downward-closed subset of `range N` of size `b` is `range b`. -/
theorem downset_eq (S : Finset ℕ) (hdc : ∀ a x, a ≤ x → x ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    have : Finset.range (x + 1) ⊆ S := fun a ha =>
      hdc a x (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hx
    have := Finset.card_le_card this
    simp at this; simp; omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

theorem bucket (N n : ℕ) (hnN : n ≤ N) (g : ℕ → ℕ)
    (hm : ∀ a b, a ≤ b → b < N → g a ≤ g b)
    (hU : ∀ i < n, Ex N (· = i) g ∧ AtMost N (· = i) g) : ∀ r < n, g r = r := by
  classical
  let F : ℕ → Finset ℕ := fun b => (Finset.range N).filter (fun r => g r < b)
  have hcard : ∀ b ≤ n, (F b).card = b := by
    intro b
    induction b with
    | zero => intro _; simp [F]
    | succ b ih =>
      intro hb
      have hsplit : F (b + 1) = F b ∪ (Finset.range N).filter (fun r => g r = b) := by
        ext r; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint (F b) ((Finset.range N).filter (fun r => g r = b)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [F, Finset.mem_filter] at h1 h2; omega
      have h1 : ((Finset.range N).filter (fun r => g r = b)).card = 1 := by
        rw [Finset.card_eq_one]
        obtain ⟨⟨r, hr, hgr⟩, hat⟩ := hU b (by omega)
        refine ⟨r, ?_⟩
        ext r'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact hat r' r h1 hr h2 hgr
        · rintro rfl; exact ⟨hr, hgr⟩
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega), h1]
  have hF : ∀ b ≤ n, F b = Finset.range b := by
    intro b hb
    have := downset_eq (F b) (by
      intro a x hax hx
      simp only [F, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, lt_of_le_of_lt (hm a x hax hx.1) hx.2⟩)
    rw [this, hcard b hb]
  intro r hr
  have h1 : r ∈ F (r + 1) := by rw [hF (r + 1) (by omega)]; simp
  have h2 : r ∉ F r := by rw [hF r (by omega)]; simp
  simp only [F, Finset.mem_filter, Finset.mem_range] at h1 h2
  omega

theorem core (N n : ℕ) (hnN : n ≤ N) (x y u : ℕ → ℕ) (S : ℕ → Prop)
    (hA : ∀ i < n, Ex N (· = 2 * i + 1) x ∧ AtMost N (· = 2 * i + 1) x)
    (hB : ∀ i < n, (Ex N (· = 2 * i) x ↔ S i) ∧ AtMost N (· = 2 * i) x)
    (hC : ∀ r < N, x r ≤ 2 * n)
    (hy : PermOn N x y) (hym : ∀ a b, a ≤ b → b < N → y a ≤ y b)
    (hu : PermOn N (markF n y) u) (hum : ∀ a b, a ≤ b → b < N → u a ≤ u b) :
    ∀ r < n, (u r = 2 * r ∧ S r) ∨ (u r = 2 * r + 1 ∧ ¬ S r) := by
  -- transfer to `y`
  have hA' : ∀ i < n, Ex N (· = 2 * i + 1) y ∧ AtMost N (· = 2 * i + 1) y := fun i hi =>
    ⟨(hy.ex_iff _).1 (hA i hi).1, hy.atMost (hA i hi).2⟩
  have hB' : ∀ i < n, (Ex N (· = 2 * i) y ↔ S i) ∧ AtMost N (· = 2 * i) y := fun i hi =>
    ⟨(hy.ex_iff _).symm.trans (hB i hi).1, hy.atMost (hB i hi).2⟩
  have _hC' : ∀ r < N, y r ≤ 2 * n := hy.all (P := fun v => v ≤ 2 * n) hC
  set z := markF n y with hzdef
  have hz2 : ∀ r, z r ≠ y r → z r = 2 * n := by
    intro r h; simp only [hzdef, markF] at h ⊢; split_ifs at h ⊢ <;> simp_all
  have hzeven : ∀ r, y r % 2 = 0 → z r = y r := by
    intro r h; simp only [hzdef, markF]; split_ifs with hc
    · omega
    · rfl
  -- no real key precedes an unmarked placeholder of its bucket
  have L : ∀ i < n, ∀ a b, a < N → b < N → y a = 2 * i → y b = 2 * i + 1 → z b = y b → False := by
    intro i hi a b ha hb hya hyb hzb
    have hab : a < b := by
      by_contra h; have := hym b a (by omega) ha; omega
    have hq1 : y a ≤ y (b - 1) := hym a (b - 1) (by omega) (by omega)
    have hq2 : y (b - 1) ≤ y b := hym (b - 1) b (by omega) hb
    have hq3 : y (b - 1) ≠ 2 * i + 1 := by
      intro h; have := (hA' i hi).2 (b - 1) b (by omega) hb h hyb; omega
    have hq : y (b - 1) = 2 * i := by omega
    have : z b = 2 * n := by
      simp only [hzdef, markF]; rw [if_pos ⟨by omega, by omega, by omega, by omega⟩]
    omega
  have hz3 : ∀ i < n, Ex N (· = i) (fun r => z r / 2) ∧ AtMost N (· = i) (fun r => z r / 2) := by
    intro i hi
    constructor
    · by_cases hS : S i
      · obtain ⟨q, hq, hyq⟩ := (hB' i hi).1.2 hS
        refine ⟨q, hq, ?_⟩; simp only at hyq ⊢
        rw [hzeven q (by omega), hyq]; omega
      · obtain ⟨q, hq, hyq⟩ := (hA' i hi).1
        try simp only at hyq
        refine ⟨q, hq, ?_⟩; try simp only
        have : z q = y q := by
          simp only [hzdef, markF]; split_ifs with hc
          · exfalso; apply hS; refine (hB' i hi).1.1 ⟨q - 1, by omega, ?_⟩; simp only; omega
          · rfl
        rw [this, hyq]; omega
    · intro r r' hr hr' h1 h2
      simp only at h1 h2
      have e1 : z r = y r := by
        by_contra h; have := hz2 r h; omega
      have e2 : z r' = y r' := by
        by_contra h; have := hz2 r' h; omega
      have c1 : y r = 2 * i ∨ y r = 2 * i + 1 := by omega
      have c2 : y r' = 2 * i ∨ y r' = 2 * i + 1 := by omega
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · exact (hB' i hi).2 r r' hr hr' c1 c2
      · exact (L i hi r r' hr hr' c1 c2 e2).elim
      · exact (L i hi r' r hr' hr c2 c1 e1).elim
      · exact (hA' i hi).2 r r' hr hr' c1 c2
  -- transfer to `u`
  have hu' : PermOn N (fun r => z r / 2) (fun r => u r / 2) := by
    obtain ⟨τ, hτ⟩ := hu; exact ⟨τ, fun r => by simp only; rw [hτ r]⟩
  have hu3 : ∀ i < n, Ex N (· = i) (fun r => u r / 2) ∧ AtMost N (· = i) (fun r => u r / 2) :=
    fun i hi => ⟨(hu'.ex_iff _).1 (hz3 i hi).1, hu'.atMost (hz3 i hi).2⟩
  have hb := bucket N n hnN (fun r => u r / 2)
    (fun a b hab hb => Nat.div_le_div_right (hum a b hab hb)) hu3
  intro r hr
  have hur := hb r hr
  try simp only at hur
  have huN : r < N := by omega
  rcases (show u r = 2 * r ∨ u r = 2 * r + 1 by omega) with h | h
  · left; refine ⟨h, ?_⟩
    obtain ⟨p, hp, hzp⟩ := (hu.ex_iff (· = 2 * r)).2 ⟨r, huN, h⟩
    try simp only at hzp
    have : z p = y p := by by_contra hh; have := hz2 p hh; omega
    exact (hB' r hr).1.1 ⟨p, hp, by simp only; omega⟩
  · right; refine ⟨h, fun hS => ?_⟩
    obtain ⟨q, hq, hyq⟩ := (hB' r hr).1.2 hS
    try simp only at hyq
    have hzq : z q = 2 * r := by rw [hzeven q (by omega), hyq]
    obtain ⟨p, hp, hup⟩ := (hu.ex_iff (· = 2 * r)).1 ⟨q, hq, hzq⟩
    try simp only at hup
    have := (hu3 r hr).2 p r hp huN (by simp only; omega) (by simp only; omega)
    subst this; omega

end OblivRAMLib.CExt

end


-- ===== Solutions.OblivRAMLib.CExt =====
section

/-! # OblivRAMLib.CExt — circuit building blocks for the Cuckoo-table Extract

* `cellC g`: a one-gate circuit that sets cell `g.t` to `g.φ (old value) (values of g.src)`.
* `passC gs`: a sequence of such gates; if the targets are distinct and no target is read by
  any gate, the result is the simultaneous update (`passC_spec`).
* `sortC d N`: the AKS/Seiferas record sorter (`OptCompactLib.netC`), relocated to base `d`,
  on `N` records of `4` words keyed by word `0`. `sortC_spec` works on an arbitrary memory. -/

namespace OblivRAMLib.CExt

open OblivCircuit OptCompact OptCompactLib

section Pass

variable {W : Type} [Inhabited W]

structure CG (W : Type) where
  t : ℕ
  src : List ℕ
  φ : W → List W → W

noncomputable def cellC (g : CG W) : Circuit W :=
  opC (g.t :: g.src).dedup (List.nodup_dedup _)
    (fun mem x => if x = g.t then g.φ (mem g.t) (g.src.map mem) else mem x)

theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl

theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this

theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _

theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega

noncomputable def passC (gs : List (CG W)) : Circuit W := seqC (gs.map cellC)

theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]

theorem passC_spec : ∀ (gs : List (CG W)), (gs.map CG.t).Nodup →
    (∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) → ∀ mem : ℕ → W,
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | g :: gs, hT, hS, mem => by
    rw [List.map_cons, List.nodup_cons] at hT
    have ih := passC_spec gs hT.2 (fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))
      (Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)))
    rw [runD_passC_cons, runD_cellC]
    constructor
    · intro a ha
      have ha1 : a ≠ g.t := fun e => ha (by simp [e])
      have ha2 : a ∉ gs.map CG.t := fun h => ha (List.mem_cons_of_mem _ h)
      rw [ih.1 a ha2, Function.update_apply, if_neg ha1]
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [ih.1 h.t hT.1, Function.update_apply, if_pos rfl]
      · rw [ih.2 h hh]
        have hne : h.t ≠ g.t := fun e => hT.1 (e ▸ List.mem_map_of_mem hh)
        rw [Function.update_apply, if_neg hne]
        congr 1
        refine List.map_congr_left (fun a ha => ?_)
        rw [Function.update_apply, if_neg]
        intro e; subst e
        exact hS g (by simp) h (by simp [hh]) ha

theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)

theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))

theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this

end Pass

section Shift

variable {W : Type}

theorem runD_shiftC (d : ℕ) : ∀ (c : Circuit W) (mem : ℕ → W),
    runD (OptShuffleAux.shiftC c d) mem =
      fun a => if a < d then mem a else runD c (fun b => mem (b + d)) (a - d)
  | [], mem => by
    funext a
    show mem a = if a < d then mem a else mem (a - d + d)
    split_ifs with h
    · rfl
    · rw [Nat.sub_add_cancel (by omega)]
  | g :: c, mem => by
    show runD (OptShuffleAux.shiftC c d)
      ((OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩) = _
    rw [runD_shiftC d c]
    funext a
    split_ifs with ha
    · exact OptShuffleAux.shiftGate_apply_low g d mem ⟨0, g.m_pos⟩ a ha
    · show runD c (fun b => (OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩ (b + d)) (a - d) =
        runD c (g.apply (fun b => mem (b + d)) ⟨0, g.m_pos⟩) (a - d)
      congr 2; funext b
      exact OptShuffleAux.shiftGate_apply_high g d mem ⟨0, g.m_pos⟩ b

theorem det_shiftC (d : ℕ) (c : Circuit W) (h : c.Deterministic) :
    (OptShuffleAux.shiftC c d).Deterministic := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'

theorem arity_shiftC (d : ℕ) (c : Circuit W) {K : ℕ} (h : c.MaxArity K) :
    (OptShuffleAux.shiftC c d).MaxArity K := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'

end Shift

section SortSec

variable {w : ℕ}

def extM {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) : ℕ → Rec w s :=
  fun r => if h : r < N then y ⟨r, h⟩ else R r

theorem extM_swap {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) (a b : Fin N) :
    extM y R ∘ Equiv.swap (a : ℕ) (b : ℕ) = extM (y ∘ Equiv.swap a b) R := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extM, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extM, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extM
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin N) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin N) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl

theorem runD_compC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (c : Comparator N)
    (y : Fin N → Rec w s) (R : ℕ → Rec w s) :
    runD (compC s key c) (lay hs (extM y R)) = lay hs (extM (recAct hs key c y) R) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extM y R c.i = y c.i := by simp [extM]
  have e2 : extM y R c.j = y c.j := by simp [extM]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extM_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl

theorem runD_netC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (R : ℕ → Rec w s) :
    ∀ (cs : List (Comparator N)) (y : Fin N → Rec w s),
    runD (netC s key cs) (lay hs (extM y R)) =
      lay hs (extM (cs.foldl (fun y c => recAct hs key c y) y) R)
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC_ext]
    exact runD_netC_ext hs key R cs _

def keyV : Word w → ℕ := fun v => v.val

/-- Record `r` (4 words) of the region at base `d`. -/
def recAt (d : ℕ) (mem : ℕ → Word w) (r : ℕ) : Rec w 4 := fun j => mem (4 * r + j + d)

noncomputable def sortC (d N : ℕ) : Circuit (Word w) :=
  OptShuffleAux.shiftC (netC 4 (keyV (w := w)) (network N).comparators) d

theorem det_sortC (d N : ℕ) : (sortC (w := w) d N).Deterministic :=
  det_shiftC d _ (det_netC _ _)

theorem arity_sortC (d N : ℕ) : (sortC (w := w) d N).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))

theorem cost_sortC (d N : ℕ) : (sortC (w := w) d N).cost ≤ 10 ^ 65 * 4 * N * Nat.clog 2 N := by
  unfold sortC; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := 4) keyV (network N).comparators
  have h2 := network_size_le N
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC 4 keyV (network N).comparators)
      ≤ (network N).comparators.length * (4 * 4) := h1
    _ ≤ 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 4) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * 4 * N * Nat.clog 2 N := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 4)
          = (705 * 10 ^ 61 * 4) * (4 * N * Nat.clog 2 N) := by ring
        _ ≤ 10 ^ 65 * (4 * N * Nat.clog 2 N) := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem sortC_spec (d N : ℕ) (mem : ℕ → Word w) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ i : Fin N, recAt d (runD (sortC d N) mem) i = recAt d mem (σ i)) ∧
      (∀ a b : Fin N, a ≤ b →
        (recAt d (runD (sortC d N) mem) a 0).val ≤ (recAt d (runD (sortC d N) mem) b 0).val) ∧
      (∀ a, a < d ∨ d + 4 * N ≤ a → runD (sortC d N) mem a = mem a) := by
  have hs : 0 < 4 := by norm_num
  set R : ℕ → Rec w 4 := unlay 4 (fun b => mem (b + d)) with hRdef
  set y : Fin N → Rec w 4 := fun i => R i with hydef
  have hyR : extM y R = R := funext fun r => by unfold extM; split_ifs <;> rfl
  have hR : (fun b => mem (b + d)) = lay hs (extM y R) := by rw [hyR, lay_unlay]
  set cs := (network N).comparators
  set F := cs.foldl (fun y c => recAct hs keyV c y) y with hF
  have hrun : runD (sortC d N) mem =
      fun a => if a < d then mem a else lay hs (extM F R) (a - d) := by
    unfold sortC; rw [runD_shiftC, hR, runD_netC_ext]
  have hrec : ∀ i : Fin N, recAt d (runD (sortC d N) mem) i = F i := by
    intro i; funext j
    unfold recAt; rw [hrun]; simp only
    rw [if_neg (by omega), show 4 * (i : ℕ) + (j : ℕ) + d - d = 4 * i + j by omega, lay_apply]
    simp [extM]
  have hfold := fold_recAct_eq hs keyV cs y
  refine ⟨permOf cs (fun i => keyV (header hs (y i))), ?_, ?_, ?_⟩
  · intro i
    rw [hrec]
    exact congrFun hfold i
  · intro a b hab
    rw [hrec, hrec]
    have hk := keys_fold_recAct hs keyV cs y
    have hmono := network_sorts N ℕ (fun i => keyV (header hs (y i)))
    unfold ComparatorNetwork.exec at hmono
    have := hmono hab
    rw [← hk] at this
    exact this
  · intro a ha
    rw [hrun]; simp only
    split_ifs with h
    · rfl
    · have h4 : N ≤ (a - d) / 4 := by omega
      unfold lay extM
      rw [dif_neg (by omega)]
      rw [hRdef]; unfold unlay
      show mem (4 * ((a - d) / 4) + (a - d) % 4 + d) = mem a
      congr 1
      have := Nat.div_add_mod (a - d) 4
      omega

end SortSec

section Range

variable {W : Type} [Inhabited W]

/-- A pass `g 0, …, g (K-1)` with distinct targets, none of them read by any gate. -/
theorem pass_range (K : ℕ) (g : ℕ → CG W)
    (hinj : ∀ r r', r < K → r' < K → (g r).t = (g r').t → r = r')
    (hsrc : ∀ r r', r < K → r' < K → (g r).t ∉ (g r').src) (mem : ℕ → W) :
    (∀ r < K, runD (passC ((List.range K).map g)) mem (g r).t =
      (g r).φ (mem (g r).t) ((g r).src.map mem)) ∧
    (∀ a, (∀ r < K, (g r).t ≠ a) → runD (passC ((List.range K).map g)) mem a = mem a) := by
  have hnd : (((List.range K).map g).map CG.t).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact hinj x y (List.mem_range.1 hx) (List.mem_range.1 hy) hxy
  have hS : ∀ a ∈ (List.range K).map g, ∀ b ∈ (List.range K).map g, a.t ∉ b.src := by
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb
    exact hsrc r r' (List.mem_range.1 hr) (List.mem_range.1 hr')
  have h := passC_spec _ hnd hS mem
  refine ⟨fun r hr => h.2 (g r) (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩), ?_⟩
  intro a ha
  apply h.1
  intro hm
  rw [List.map_map] at hm
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
  exact ha r (List.mem_range.1 hr) e

end Range

section Extract

variable {w : ℕ}

def wN (w m : ℕ) : Word w := OblivRAM.Word.ofNat w m

theorem wN_val {m : ℕ} (h : m < 2 ^ w) : (wN w m).val = m := Nat.mod_eq_of_lt h

/-- Key pass. Record `r < M0` (table, scratch, stash): key `2·idx` if its flag is `1`, else
`2n`. Record `M0 + i` (placeholder `i`): key `2i+1`. -/
def keyG (n d M0 r : ℕ) : CG (Word w) where
  t := 4 * r + d
  src := [4 * r + 3 + d]
  φ := fun f l => if r < M0 then
      (if f = wN w 1 then wN w (2 * (l.headD (Word.zero w)).val) else wN w (2 * n))
    else wN w (2 * (r - M0) + 1)

/-- Mark pass: word 3 of record `r+1` becomes `1` iff record `r` holds a real key `2i < 2n`
and record `r+1` the placeholder key `2i+1`. -/
def markG (n d r : ℕ) : CG (Word w) where
  t := 4 * (r + 1) + 3 + d
  src := [4 * r + d, 4 * (r + 1) + d]
  φ := fun _ l =>
    if (l.getD 0 (Word.zero w)).val % 2 = 0 ∧ (l.getD 0 (Word.zero w)).val < 2 * n ∧
        (l.getD 1 (Word.zero w)).val = (l.getD 0 (Word.zero w)).val + 1
    then wN w 1 else Word.zero w

/-- Apply pass: a marked record (`r ≥ 1`) gets key `2n`. -/
def applyG (n d r : ℕ) : CG (Word w) where
  t := 4 * (r + 1) + d
  src := [4 * (r + 1) + 3 + d]
  φ := fun v l => if l.headD (Word.zero w) = wN w 1 then wN w (2 * n) else v

/-- Output pass: cell `a = 3i + k` of the output array. -/
def outG (n d a : ℕ) : CG (Word w) where
  t := a
  src := [4 * (a / 3) + a % 3 + d]
  φ := fun _ l => if a % 3 = 0 then
      (if (l.headD (Word.zero w)).val % 2 = 0 ∧ (l.headD (Word.zero w)).val < 2 * n then wN w 1
        else Word.zero w)
    else l.headD (Word.zero w)

/-- The Extract circuit on `M0` table/stash records at base `d`, plus `n` placeholders. -/
noncomputable def extC (n d M0 : ℕ) : Circuit (Word w) :=
  passC ((List.range (M0 + n)).map (keyG n d M0)) ++ sortC d (M0 + n) ++
  passC ((List.range (M0 + n - 1)).map (markG n d)) ++
  passC ((List.range (M0 + n - 1)).map (applyG n d)) ++ sortC d (M0 + n) ++
  passC ((List.range (3 * n)).map (outG n d))

theorem det_extC (n d M0 : ℕ) : (extC (w := w) n d M0).Deterministic := by
  unfold extC
  repeat' first | apply det_append | apply det_passC | apply det_sortC

theorem arity_extC (n d M0 : ℕ) : (extC (w := w) n d M0).MaxArity 8 := by
  unfold extC
  repeat' first | apply arity_append | apply arity_sortC
  all_goals apply arity_passC; intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg
  all_goals simp [keyG, markG, applyG, outG]

theorem cost_extC (n d M0 : ℕ) : (extC (w := w) n d M0).cost ≤
    2 * (10 ^ 65 * 4 * (M0 + n) * Nat.clog 2 (M0 + n)) + 9 * (M0 + n) + 6 * n := by
  unfold extC
  simp only [cost_append]
  have h1 := cost_passC (W := Word w) ((List.range (M0 + n)).map (keyG n d M0)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [keyG])
  have h2 := cost_passC (W := Word w) ((List.range (M0 + n - 1)).map (markG n d)) (B := 3)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [markG])
  have h3 := cost_passC (W := Word w) ((List.range (M0 + n - 1)).map (applyG n d)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [applyG])
  have h4 := cost_passC (W := Word w) ((List.range (3 * n)).map (outG n d)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [outG])
  have h5 := cost_sortC (w := w) d (M0 + n)
  simp only [List.length_map, List.length_range] at h1 h2 h3 h4
  have : M0 + n - 1 ≤ M0 + n := Nat.sub_le _ _
  nlinarith

end Extract

section ExtractSem

variable {w : ℕ}

theorem rec0 (d : ℕ) (mem : ℕ → Word w) (r : ℕ) : recAt d mem r 0 = mem (4 * r + d) := by
  simp [recAt]

theorem recj (d : ℕ) (mem : ℕ → Word w) (r : ℕ) (j : Fin 4) :
    recAt d mem r j = mem (4 * r + j + d) := rfl

/-- Records carried through a sort: word `j` of output record `i` is word `j` of input
record `σ i`. -/
theorem sort_word {d N : ℕ} {m m' : ℕ → Word w} {σ : Equiv.Perm (Fin N)}
    (h : ∀ i : Fin N, recAt d m' i = recAt d m (σ i)) (i : Fin N) (j : ℕ) (hj : j < 4) :
    m' (4 * i + j + d) = m (4 * (σ i : ℕ) + j + d) := by
  have := congrFun (h i) ⟨j, hj⟩; simpa [recj] using this

theorem extC_spec (n d M0 : ℕ) (hw : 2 * n + 2 ≤ 2 ^ w) (hd : 3 * n ≤ d)
    (X : Fin n → OblivHT.Elem w) (mem : ℕ → Word w)
    (H1 : ∀ r, r < M0 → mem (4 * r + d) = wN w 1 →
      ∃ h : (mem (4 * r + 3 + d)).val < n,
        X ⟨_, h⟩ = some (mem (4 * r + 1 + d), mem (4 * r + 2 + d)))
    (H2 : ∀ r r', r < M0 → r' < M0 → mem (4 * r + d) = wN w 1 → mem (4 * r' + d) = wN w 1 →
      mem (4 * r + 3 + d) = mem (4 * r' + 3 + d) → r = r')
    (H3 : ∀ i : Fin n, X i ≠ none →
      ∃ r, r < M0 ∧ mem (4 * r + d) = wN w 1 ∧ (mem (4 * r + 3 + d)).val = i) :
    OblivHT.readArr n (runD (extC n d M0) mem) = X := by
  classical
  set N := M0 + n with hN
  have hpow : ∀ m, m ≤ 2 * n + 1 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hone_ne : wN w 1 ≠ Word.zero w := by
    intro h; have := congrArg Fin.val h; rw [hpow 1 (by omega)] at this
    simp [Word.zero] at this
  set m1 := runD (passC ((List.range N).map (keyG n d M0))) mem with hm1
  set m2 := runD (sortC d N) m1 with hm2
  set m3 := runD (passC ((List.range (N - 1)).map (markG (w := w) n d))) m2 with hm3
  set m4 := runD (passC ((List.range (N - 1)).map (applyG (w := w) n d))) m3 with hm4
  set m5 := runD (sortC d N) m4 with hm5
  set m6 := runD (passC ((List.range (3 * n)).map (outG (w := w) n d))) m5 with hm6
  have hrun : runD (extC n d M0) mem = m6 := by
    unfold extC; simp only [runD_append]; rfl
  rw [hrun]
  -- stage 1: keys
  obtain ⟨k1, k2⟩ := pass_range N (keyG (w := w) n d M0)
    (fun r r' _ _ h => by simp only [keyG] at h; omega)
    (fun r r' _ _ => by simp only [keyG, List.mem_singleton]; omega) mem
  simp only [keyG, List.map_cons, List.map_nil, List.headD_cons] at k1 k2
  rw [← hm1] at k1 k2
  set x : ℕ → ℕ := fun r => (m1 (4 * r + d)).val with hx
  have hx_real : ∀ r, r < M0 → mem (4 * r + d) = wN w 1 → x r = 2 * (mem (4 * r + 3 + d)).val := by
    intro r hr hf
    obtain ⟨hi, _⟩ := H1 r hr hf
    simp only [hx]; rw [k1 r (by omega), if_pos hr, if_pos hf, hpow _ (by omega)]
  have hx_non : ∀ r, r < M0 → mem (4 * r + d) ≠ wN w 1 → x r = 2 * n := by
    intro r hr hf
    simp only [hx]; rw [k1 r (by omega), if_pos hr, if_neg hf, hpow _ (by omega)]
  have hx_ph : ∀ r, M0 ≤ r → r < N → x r = 2 * (r - M0) + 1 := by
    intro r hr hr'
    simp only [hx]; rw [k1 r hr', if_neg (by omega), hpow _ (by omega)]
  have hm1_other : ∀ r j, 0 < j → j < 4 → m1 (4 * r + j + d) = mem (4 * r + j + d) := by
    intro r j hj hj'; exact k2 _ (fun r' _ => by omega)
  set S : ℕ → Prop := fun i => ∃ h : i < n, X ⟨i, h⟩ ≠ none with hS
  have hA : ∀ i < n, Ex N (· = 2 * i + 1) x ∧ AtMost N (· = 2 * i + 1) x := by
    intro i hi
    constructor
    · exact ⟨M0 + i, by omega, by simp only; rw [hx_ph _ (by omega) (by omega)]; omega⟩
    · intro r r' hr hr' h1 h2
      try simp only at h1 h2
      have e : ∀ q, q < N → x q = 2 * i + 1 → q = M0 + i := by
        intro q hq hxq
        by_cases hq0 : q < M0
        · by_cases hf : mem (4 * q + d) = wN w 1
          · rw [hx_real q hq0 hf] at hxq; omega
          · rw [hx_non q hq0 hf] at hxq; omega
        · rw [hx_ph q (by omega) hq] at hxq; omega
      rw [e r hr h1, e r' hr' h2]
  have hreal_of : ∀ q i, q < N → i < n → x q = 2 * i →
      q < M0 ∧ mem (4 * q + d) = wN w 1 ∧ (mem (4 * q + 3 + d)).val = i := by
    intro q i hq hi hxq
    by_cases hq0 : q < M0
    · by_cases hf : mem (4 * q + d) = wN w 1
      · rw [hx_real q hq0 hf] at hxq; exact ⟨hq0, hf, by omega⟩
      · rw [hx_non q hq0 hf] at hxq; omega
    · rw [hx_ph q (by omega) hq] at hxq; omega
  have hB : ∀ i < n, (Ex N (· = 2 * i) x ↔ S i) ∧ AtMost N (· = 2 * i) x := by
    intro i hi
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨hq0, hf, hidx⟩ := hreal_of q i hq hi hxq
      obtain ⟨hlt, hX⟩ := H1 q hq0 hf
      refine ⟨hi, ?_⟩
      have : (⟨(mem (4 * q + 3 + d)).val, hlt⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext hidx
      rw [← this, hX]; simp
    · rintro ⟨hi', hX⟩
      obtain ⟨q, hq0, hf, hidx⟩ := H3 ⟨i, hi'⟩ hX
      exact ⟨q, by omega, by simp only; rw [hx_real q hq0 hf, hidx]⟩
    · intro r r' hr hr' h1 h2
      obtain ⟨a1, b1, c1⟩ := hreal_of r i hr hi h1
      obtain ⟨a2, b2, c2⟩ := hreal_of r' i hr' hi h2
      exact H2 r r' a1 a2 b1 b2 (Fin.ext (by rw [c1, c2]))
  have hC : ∀ r < N, x r ≤ 2 * n := by
    intro r hr
    by_cases hq0 : r < M0
    · by_cases hf : mem (4 * r + d) = wN w 1
      · rw [hx_real r hq0 hf]; obtain ⟨hlt, _⟩ := H1 r hq0 hf; omega
      · rw [hx_non r hq0 hf]
    · rw [hx_ph r (by omega) hr]; omega
  -- stage 2: first sort
  obtain ⟨σ1, s1rec, s1mono, _⟩ := sortC_spec d N m1
  rw [← hm2] at s1rec s1mono
  set y : ℕ → ℕ := fun r => (m2 (4 * r + d)).val with hy
  have hyP : PermOn N x y := ⟨σ1, fun i => by
    show (m2 (4 * (i : ℕ) + d)).val = (m1 (4 * ((σ1 i : Fin N) : ℕ) + d)).val
    rw [← rec0 d m2, ← rec0 d m1, s1rec]⟩
  have hym : ∀ a b, a ≤ b → b < N → y a ≤ y b := by
    intro a b hab hb
    have := s1mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [rec0, hy] using this
  -- stages 3, 4: mark and apply
  obtain ⟨mk1, mk2⟩ := pass_range (N - 1) (markG (w := w) n d)
    (fun r r' _ _ h => by simp only [markG] at h; omega)
    (fun r r' _ _ => by simp only [markG, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false]; omega) m2
  simp only [markG, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ] at mk1 mk2
  rw [← hm3] at mk1 mk2
  obtain ⟨ap1, ap2⟩ := pass_range (N - 1) (applyG (w := w) n d)
    (fun r r' _ _ h => by simp only [applyG] at h; omega)
    (fun r r' _ _ => by simp only [applyG, List.mem_singleton]; omega) m3
  simp only [applyG, List.map_cons, List.map_nil, List.headD_cons] at ap1 ap2
  rw [← hm4] at ap1 ap2
  have hz : ∀ r < N, (m4 (4 * r + d)).val = markF n y r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      rw [ap2 _ (fun r' _ => by omega), mk2 _ (fun r' _ => by omega)]
      simp [markF, hy]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [ap1 r' (by omega), mk1 r' (by omega), mk2 _ (fun r'' _ => by omega)]
      simp only [markF, hy, Nat.add_sub_cancel]
      split_ifs <;> first
        | exact hpow _ (by omega)
        | rfl
        | (exfalso; exact hone_ne (by assumption))
        | (exfalso; exact hone_ne (Eq.symm (by assumption)))
        | (exfalso; exact (by assumption : ¬ (wN w 1 = wN w 1)) rfl)
        | (exfalso; omega)
        | simp_all
  have hm4_data : ∀ r j, 0 < j → j < 3 → m4 (4 * r + j + d) = m2 (4 * r + j + d) := by
    intro r j hj hj'
    rw [ap2 _ (fun r' _ => by omega), mk2 _ (fun r' _ => by omega)]
  -- stage 5: second sort
  obtain ⟨σ2, s2rec, s2mono, _⟩ := sortC_spec d N m4
  rw [← hm5] at s2rec s2mono
  set u : ℕ → ℕ := fun r => (m5 (4 * r + d)).val with hu
  have huP : PermOn N (markF n y) u := ⟨σ2, fun i => by
    show (m5 (4 * (i : ℕ) + d)).val = markF n y (σ2 i)
    rw [← rec0 d m5, s2rec, rec0, hz _ (σ2 i).2]⟩
  have hum : ∀ a b, a ≤ b → b < N → u a ≤ u b := by
    intro a b hab hb
    have := s2mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [rec0, hu] using this
  have hcore := core N n (by omega) x y u S hA hB hC hyP hym huP hum
  -- stage 6: output
  obtain ⟨o1, _⟩ := pass_range (3 * n) (outG (w := w) n d)
    (fun r r' _ _ h => by simpa [outG] using h)
    (fun r r' hr hr' => by simp only [outG, List.mem_singleton]; omega) m5
  simp only [outG, List.map_cons, List.map_nil, List.headD_cons] at o1
  rw [← hm6] at o1
  funext i
  have hi := i.2
  have e0 : m6 (3 * i + 0) = if (m5 (4 * i + d)).val % 2 = 0 ∧ (m5 (4 * i + d)).val < 2 * n
      then wN w 1 else Word.zero w := by
    rw [o1 _ (by omega)]
    rw [if_pos (by omega)]
    have h1 : (3 * (i : ℕ) + 0) / 3 = i := by omega
    have h2 : (3 * (i : ℕ) + 0) % 3 = 0 := by omega
    rw [h1, h2, Nat.add_zero]
    exact if_congr Iff.rfl rfl rfl
  have e1 : ∀ j, 0 < j → j < 3 → m6 (3 * i + j) = m5 (4 * i + j + d) := by
    intro j hj hj'
    rw [o1 _ (by omega), if_neg (by omega)]
    have h1 : (3 * (i : ℕ) + j) / 3 = i := by omega
    have h2 : (3 * (i : ℕ) + j) % 3 = j := by omega
    rw [h1, h2]
  unfold OblivHT.readArr OblivHT.decElem
  simp only
  have f0 : m6 (3 * ↑i + ↑(0 : Fin 3)) = m6 (3 * i + 0) := rfl
  have f1 : m6 (3 * ↑i + ↑(1 : Fin 3)) = m5 (4 * i + 1 + d) := e1 1 (by norm_num) (by norm_num)
  have f2 : m6 (3 * ↑i + ↑(2 : Fin 3)) = m5 (4 * i + 2 + d) := e1 2 (by norm_num) (by norm_num)
  rw [f0, f1, f2, e0]
  have hval := hcore i hi
  simp only [hu] at hval
  split_ifs with hc hd2 hd2
  · rcases hval with ⟨hu1, hSi⟩ | ⟨hu1, _⟩
    · -- the record at position i comes from input record p
      have hiN : (i : ℕ) < N := by omega
      set q := σ2 ⟨i, hiN⟩ with hq
      set p := σ1 q with hp
      have hzq : markF n y q = 2 * i := by
        rw [← hz _ q.2]; have := congrFun (s2rec ⟨i, hiN⟩) 0
        simp only [rec0] at this; rw [← this]; exact hu1
      have hyq : y q = 2 * i := by
        unfold markF at hzq; split_ifs at hzq <;> omega
      have hxp : x p = 2 * i := by
        have := congrFun (s1rec q) 0; simp only [rec0] at this
        simp only [hy] at hyq; simp only [hx]; rw [← this]; exact hyq
      obtain ⟨hp0, hf, hidx⟩ := hreal_of p i (p.2) hi hxp
      obtain ⟨hlt, hX⟩ := H1 p hp0 hf
      have hdata : ∀ j, 0 < j → j < 3 → m5 (4 * i + j + d) = mem (4 * (p : ℕ) + j + d) := by
        intro j hj hj'
        rw [sort_word s2rec ⟨i, hiN⟩ j (by omega), hm4_data _ j hj hj',
          sort_word s1rec q j (by omega), hm1_other _ j hj (by omega)]
      rw [hdata 1 (by norm_num) (by norm_num), hdata 2 (by norm_num) (by norm_num)]
      have : (⟨(mem (4 * (p : ℕ) + 3 + d)).val, hlt⟩ : Fin n) = i := Fin.ext hidx
      rw [← this, hX]
    · exfalso; omega
  · exact absurd rfl hd2
  · exact absurd hd2.symm hone_ne
  · rcases hval with ⟨hu1, _⟩ | ⟨hu1, hSi⟩
    · exfalso; apply hc; omega
    · by_contra hne
      exact hSi ⟨hi, fun h => hne h.symm⟩

end ExtractSem

end OblivRAMLib.CExt

end


-- ===== Solutions.OblivRAMLib.CkSort =====
section

/-! # OblivRAMLib.CkSort — the relocated AKS record sorter on 16-word records

`recR d mem r j = mem (16 r + j + d)`. `sortR d N` sorts the `N` records at base `d` by word `0`
(`sortR_spec`: a permutation, sorted, memory outside the region unchanged). -/

namespace OblivRAMLib.CkSort

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt

variable {w : ℕ}

/-- Record `r` (16 words) of the region at base `d`. -/
def recR (d : ℕ) (mem : ℕ → Word w) (r : ℕ) : Rec w 16 := fun j => mem (16 * r + j + d)

noncomputable def sortR (d N : ℕ) : Circuit (Word w) :=
  OptShuffleAux.shiftC (netC 16 (keyV (w := w)) (network N).comparators) d

theorem det_sortR (d N : ℕ) : (sortR (w := w) d N).Deterministic :=
  det_shiftC d _ (det_netC _ _)

theorem arity_sortR (d N : ℕ) : (sortR (w := w) d N).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))

theorem cost_sortR (d N : ℕ) : (sortR (w := w) d N).cost ≤ 10 ^ 66 * N * Nat.clog 2 N := by
  unfold sortR; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := 16) keyV (network N).comparators
  have h2 := network_size_le N
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC 16 keyV (network N).comparators)
      ≤ (network N).comparators.length * (4 * 16) := h1
    _ ≤ 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 16) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 66 * N * Nat.clog 2 N := by
      have : 705 * 10 ^ 61 * 64 ≤ 10 ^ 66 := by norm_num
      calc 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 16)
          = (705 * 10 ^ 61 * 64) * (N * Nat.clog 2 N) := by ring
        _ ≤ 10 ^ 66 * (N * Nat.clog 2 N) := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem sortR_spec (d N : ℕ) (mem : ℕ → Word w) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ i : Fin N, recR d (runD (sortR d N) mem) i = recR d mem (σ i)) ∧
      (∀ a b : Fin N, a ≤ b →
        (recR d (runD (sortR d N) mem) a 0).val ≤ (recR d (runD (sortR d N) mem) b 0).val) ∧
      (∀ a, a < d ∨ d + 16 * N ≤ a → runD (sortR d N) mem a = mem a) := by
  have hs : 0 < 16 := by norm_num
  set R : ℕ → Rec w 16 := unlay 16 (fun b => mem (b + d)) with hRdef
  set y : Fin N → Rec w 16 := fun i => R i with hydef
  have hyR : extM y R = R := funext fun r => by unfold extM; split_ifs <;> rfl
  have hR : (fun b => mem (b + d)) = lay hs (extM y R) := by rw [hyR, lay_unlay]
  set cs := (network N).comparators
  set F := cs.foldl (fun y c => recAct hs keyV c y) y with hF
  have hrun : runD (sortR d N) mem =
      fun a => if a < d then mem a else lay hs (extM F R) (a - d) := by
    unfold sortR; rw [runD_shiftC, hR, runD_netC_ext]
  have hrec : ∀ i : Fin N, recR d (runD (sortR d N) mem) i = F i := by
    intro i; funext j
    unfold recR; rw [hrun]; simp only
    rw [if_neg (by omega), show 16 * (i : ℕ) + (j : ℕ) + d - d = 16 * i + j by omega, lay_apply]
    simp [extM]
  have hfold := fold_recAct_eq hs keyV cs y
  refine ⟨permOf cs (fun i => keyV (header hs (y i))), ?_, ?_, ?_⟩
  · intro i
    rw [hrec]
    exact congrFun hfold i
  · intro a b hab
    rw [hrec, hrec]
    have hk := keys_fold_recAct hs keyV cs y
    have hmono := network_sorts N ℕ (fun i => keyV (header hs (y i)))
    unfold ComparatorNetwork.exec at hmono
    have := hmono hab
    rw [← hk] at this
    exact this
  · intro a ha
    rw [hrun]; simp only
    split_ifs with h
    · rfl
    · have h4 : N ≤ (a - d) / 16 := by omega
      unfold lay extM
      rw [dif_neg (by omega)]
      rw [hRdef]; unfold unlay
      show mem (16 * ((a - d) / 16) + (a - d) % 16 + d) = mem a
      congr 1
      have := Nat.div_add_mod (a - d) 16
      omega

end OblivRAMLib.CkSort

end


-- ===== Solutions.OblivRAMLib.CkWin =====
section

/-! # OblivRAMLib.CkWin — word passes on 16-word records, window lemmas on sorted arrays -/

namespace OblivRAMLib.CkWin

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort

variable {w : ℕ}

/-- Cell of word `j` of record `p` at base `d`. -/
def cl (d p j : ℕ) : ℕ := 16 * p + j + d

theorem recR_cl (d : ℕ) (mem : ℕ → Word w) (p : ℕ) (j : Fin 16) :
    recR d mem p j = mem (cl d p j) := rfl

theorem cl_inj {d p p' j j' : ℕ} (hj : j < 16) (hj' : j' < 16) (h : cl d p j = cl d p' j') :
    p = p' ∧ j = j' := by unfold cl at h; omega

/-- Sorting carries words along: word `j` of output record `i` is word `j` of input record `σ i`. -/
theorem sortR_word {d N : ℕ} {m m' : ℕ → Word w} {σ : Equiv.Perm (Fin N)}
    (h : ∀ i : Fin N, recR d m' i = recR d m (σ i)) (i : Fin N) (j : ℕ) (hj : j < 16) :
    m' (cl d i j) = m (cl d (σ i) j) := by
  have := congrFun (h i) ⟨j, hj⟩; simpa [recR, cl] using this

/-! ### Word passes -/

def wG (d j : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w) (p : ℕ) :
    CG (Word w) := ⟨cl d p j, src p, φ p⟩

noncomputable def wpass (d j N : ℕ) (src : ℕ → List ℕ)
    (φ : ℕ → Word w → List (Word w) → Word w) : Circuit (Word w) :=
  passC ((List.range N).map (wG d j src φ))

theorem wpass_spec (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w)
    (hj : j < 16) (hsrc : ∀ p p', p < N → p' < N → cl d p j ∉ src p') (mem : ℕ → Word w) :
    (∀ p < N, runD (wpass d j N src φ) mem (cl d p j) = φ p (mem (cl d p j)) ((src p).map mem)) ∧
    (∀ a, (∀ p < N, cl d p j ≠ a) → runD (wpass d j N src φ) mem a = mem a) :=
  pass_range N (wG d j src φ) (fun r r' _ _ h => by simp only [wG] at h; unfold cl at h; omega)
    hsrc mem

theorem det_wpass (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w) :
    (wpass d j N src φ).Deterministic := det_passC _

theorem arity_wpass (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w)
    (h : ∀ p, (src p).length ≤ 7) : (wpass d j N src φ).MaxArity 8 :=
  arity_passC _ (fun g hg => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; have := h p; simp only [wG]; omega)

theorem cost_wpass (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w)
    (h : ∀ p, (src p).length ≤ 7) : (wpass d j N src φ).cost ≤ 8 * N := by
  have := cost_passC (W := Word w) ((List.range N).map (wG d j src φ)) (B := 8)
    (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; have := h p; simp only [wG]; omega)
  simp only [List.length_map, List.length_range] at this; unfold wpass; linarith

/-! ### Window lemmas on sorted arrays -/

/-- Monotone on `[0, N)`. -/
def Mono (N : ℕ) (y : ℕ → ℕ) : Prop := ∀ a b, a ≤ b → b < N → y a ≤ y b

def grp (N : ℕ) (y : ℕ → ℕ) (v : ℕ) : Finset ℕ := (Finset.range N).filter fun r => y r = v

theorem grp_card_ge (N : ℕ) (y : ℕ → ℕ) (v lo k : ℕ) (hk : lo + k ≤ N)
    (h : ∀ r, lo ≤ r → r < lo + k → y r = v) : k ≤ (grp N y v).card := by
  have : Finset.Ico lo (lo + k) ⊆ grp N y v := by
    intro r hr; simp only [Finset.mem_Ico] at hr
    simp only [grp, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h r hr.1 hr.2⟩
  have := Finset.card_le_card this; simpa using this

/-- The group of `y q` is an interval `[lo, hi]` around `q`. -/
theorem grp_interval {N : ℕ} {y : ℕ → ℕ} (hm : Mono N y) {q : ℕ} (hq : q < N) :
    ∃ lo hi, lo ≤ q ∧ q ≤ hi ∧ hi < N ∧ (grp N y (y q)).card = hi + 1 - lo ∧
      ∀ r, r < N → (y r = y q ↔ lo ≤ r ∧ r ≤ hi) := by
  set S := grp N y (y q)
  have hqS : q ∈ S := by simp [S, grp, hq]
  have hne : S.Nonempty := ⟨q, hqS⟩
  set lo := S.min' hne
  set hi := S.max' hne
  have hlo : lo ∈ S := S.min'_mem hne
  have hhi : hi ∈ S := S.max'_mem hne
  simp only [S, grp, Finset.mem_filter, Finset.mem_range] at hlo hhi
  have hloq : lo ≤ q := S.min'_le q hqS
  have hqhi : q ≤ hi := S.le_max' q hqS
  have hiff : ∀ r, r < N → (y r = y q ↔ lo ≤ r ∧ r ≤ hi) := by
    intro r hr
    constructor
    · intro h
      have hrS : r ∈ S := by simp [S, grp, hr, h]
      exact ⟨S.min'_le r hrS, S.le_max' r hrS⟩
    · rintro ⟨h1, h2⟩
      have := hm lo r h1 hr; have := hm r hi h2 hhi.1; omega
  refine ⟨lo, hi, hloq, hqhi, hhi.1, ?_, hiff⟩
  have : S = Finset.Icc lo hi := by
    ext r; simp only [S, grp, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hr, h⟩; exact (hiff r hr).1 h
    · rintro ⟨h1, h2⟩; exact ⟨by omega, (hiff r (by omega)).2 ⟨h1, h2⟩⟩
  rw [this]; simp

/-- In a sorted array, the group of `y q` has at least `4` elements iff some window of `4`
consecutive positions containing `q` has equal end keys. -/
theorem win4 {N : ℕ} {y : ℕ → ℕ} (hm : Mono N y) {q : ℕ} (hq : q < N) :
    4 ≤ (grp N y (y q)).card ↔
      ∃ a, a ≤ 3 ∧ 3 ≤ q + a ∧ q + a < N ∧ y (q + a - 3) = y q ∧ y (q + a) = y q := by
  obtain ⟨lo, hi, h1, h2, h3, hc, hiff⟩ := grp_interval hm hq
  constructor
  · intro h4
    rw [hc] at h4
    by_cases hq3 : lo + 3 ≤ q
    · exact ⟨0, by omega, by omega, by omega, (hiff _ (by omega)).2 ⟨by omega, by omega⟩,
        (hiff _ (by omega)).2 ⟨by omega, by omega⟩⟩
    · refine ⟨lo + 3 - q, by omega, by omega, by omega, ?_, ?_⟩
      · exact (hiff _ (by omega)).2 ⟨by omega, by omega⟩
      · exact (hiff _ (by omega)).2 ⟨by omega, by omega⟩
  · rintro ⟨a, ha, ha3, haN, e1, e2⟩
    have k1 := (hiff _ (by omega)).1 e1
    have k2 := (hiff _ (by omega)).1 e2
    rw [hc]; omega

/-- Rank of `q` inside its group, read from the two previous keys. -/
def rk (y : ℕ → ℕ) (q : ℕ) : ℕ :=
  (if 1 ≤ q ∧ y (q - 1) = y q then 1 else 0) + (if 2 ≤ q ∧ y (q - 2) = y q then 1 else 0)

/-- In groups of at most `3`, the rank is below `3` and determines the position. -/
theorem rk_spec {N : ℕ} {y : ℕ → ℕ} (hm : Mono N y) {q : ℕ} (hq : q < N)
    (h3 : (grp N y (y q)).card ≤ 3) :
    rk y q < 3 ∧ ∀ q', q' < N → y q' = y q → rk y q' = rk y q → q' = q := by
  obtain ⟨lo, hi, h1, h2, h3', hc, hiff⟩ := grp_interval hm hq
  rw [hc] at h3
  have hrk : ∀ q', q' < N → y q' = y q → rk y q' = q' - lo := by
    intro q' hq' he
    have k := (hiff q' hq').1 he
    unfold rk
    have e1 : (1 ≤ q' ∧ y (q' - 1) = y q') ↔ lo + 1 ≤ q' := by
      constructor
      · rintro ⟨a, b⟩; rw [he] at b; have := (hiff _ (by omega)).1 b; omega
      · intro a; exact ⟨by omega, by rw [he]; exact (hiff _ (by omega)).2 ⟨by omega, by omega⟩⟩
    have e2 : (2 ≤ q' ∧ y (q' - 2) = y q') ↔ lo + 2 ≤ q' := by
      constructor
      · rintro ⟨a, b⟩; rw [he] at b; have := (hiff _ (by omega)).1 b; omega
      · intro a; exact ⟨by omega, by rw [he]; exact (hiff _ (by omega)).2 ⟨by omega, by omega⟩⟩
    by_cases c1 : lo + 1 ≤ q' <;> by_cases c2 : lo + 2 ≤ q' <;>
      simp only [e1, e2, c1, c2, if_true, if_false] <;> omega
  refine ⟨by rw [hrk q hq rfl]; omega, fun q' hq' he hr => ?_⟩
  rw [hrk q' hq' he, hrk q hq rfl] at hr
  have := (hiff q' hq').1 he
  omega

/-- Group sizes are invariant under permutation of the array. -/
theorem grp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) {x y : ℕ → ℕ} (h : ∀ i : Fin N, y i = x (σ i))
    (v : ℕ) : (grp N y v).card = (grp N x v).card := by
  apply Finset.card_bij (fun r hr => (σ ⟨r, Finset.mem_range.1 (Finset.mem_filter.1 hr).1⟩ : ℕ))
  · intro r hr
    simp only [grp, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨(σ _).2, ?_⟩
    rw [← h]; exact hr.2
  · intro r hr r' hr' he
    have := σ.injective (Fin.ext he)
    simpa using congrArg Fin.val this
  · intro r hr
    simp only [grp, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨σ.symm ⟨r, hr.1⟩, ?_, by simp⟩
    simp only [grp, Finset.mem_filter, Finset.mem_range]
    refine ⟨(σ.symm _).2, ?_⟩
    rw [h]; simp [hr.2]

/-- A sorted rearrangement of a permutation of `[0, N)` is the identity. -/
theorem sorted_perm_id {N : ℕ} (σ : Equiv.Perm (Fin N)) {x y : ℕ → ℕ}
    (hx : ∀ i : Fin N, x i = i) (h : ∀ i : Fin N, y i = x (σ i)) (hm : Mono N y) :
    ∀ r < N, y r = r := by
  apply bucket N N le_rfl y hm
  intro i hi
  constructor
  · refine ⟨σ.symm ⟨i, hi⟩, (σ.symm _).2, ?_⟩
    simp only; rw [h, hx]; simp
  · intro r r' hr hr' e1 e2
    rw [h ⟨r, hr⟩, hx] at e1; rw [h ⟨r', hr'⟩, hx] at e2
    have : σ ⟨r, hr⟩ = σ ⟨r', hr'⟩ := Fin.ext (by rw [e1, e2])
    simpa using congrArg Fin.val (σ.injective this)

end OblivRAMLib.CkWin

end


-- ===== Solutions.OblivRAMLib.CkPeel =====
section

/-! # OblivRAMLib.CkPeel — degree peeling with bins of capacity 3 (abstract analysis)

Edge `i < n` has endpoints `b i 0`, `b i 1` (bins). State codes: `0` dummy, `1` active,
`2` assigned to `b i 0`, `3` assigned to `b i 1`. One round (`step`): an active edge goes to
its first endpoint whose active degree is `≤ 3`; if both have degree `≥ 4` it stays active.

* `inv_iter`: every bin holds at most `3` assigned edges (unconditionally).
* `active_iter_le`: if every set `F` of real edges satisfies `|F| ≤ |bins F| + s` (true when
  a Cuckoo assignment with at most `s` stashed elements exists), then after `L` rounds with
  `n < 2^L` at most `2s` edges are still active. -/

namespace OblivRAMLib.CkPeel

variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)

def deg (st : Fin n → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v).card

def step (st : Fin n → ℕ) : Fin n → ℕ := fun i =>
  if st i = 1 then (if deg b st (b i 0) ≤ 3 then 2 else if deg b st (b i 1) ≤ 3 then 3 else 1)
  else st i

def held (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Prop :=
  (st i = 2 ∧ b i 0 = v) ∨ (st i = 3 ∧ b i 1 = v)

instance (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Decidable (held b st i v) := by
  unfold held; infer_instance

def hold (st : Fin n → ℕ) (v : ℕ) : ℕ := (Finset.univ.filter fun i => held b st i v).card

def iter (L : ℕ) (st : Fin n → ℕ) : Fin n → ℕ := (step b)^[L] st

def Inv (st : Fin n → ℕ) : Prop := ∀ v, hold b st v ≤ 3 ∧ (0 < hold b st v → deg b st v = 0)

theorem step_active {st : Fin n → ℕ} {i : Fin n} (h : step b st i = 1) : st i = 1 := by
  unfold step at h; split_ifs at h with h1 <;> first | exact h1 | omega

theorem deg_step_le (st : Fin n → ℕ) (v : ℕ) : deg b (step b st) v ≤ deg b st v := by
  unfold deg
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨step_active b hp.1, hp.2⟩

theorem step_inv {st : Fin n → ℕ} (h : Inv b st) : Inv b (step b st) := by
  classical
  intro v
  obtain ⟨h1, h2⟩ := h v
  by_cases hl : deg b st v ≤ 3
  · -- no active edge stays at `v`
    have hd : deg b (step b st) v = 0 := by
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, t⟩ - ⟨ha, hb⟩
      have ha' := step_active b ha
      unfold step at ha
      rw [if_pos ha'] at ha
      fin_cases t
      · simp only [Fin.zero_eta] at hb; rw [hb, if_pos hl] at ha; omega
      · simp only [Fin.mk_one] at hb
        split_ifs at ha with q1 q2
        · omega
        · omega
        · exact q2 (hb ▸ hl)
    refine ⟨?_, fun _ => hd⟩
    by_cases hz : hold b st v = 0
    · -- new holders inject into the active incidences at `v`
      have hsub : hold b (step b st) v ≤ deg b st v := by
        unfold hold deg
        refine Finset.card_le_card_of_injOn
          (fun i => (i, if step b st i = 2 then (0 : Fin 2) else 1)) ?_ ?_
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
          have hnot : ¬ held b st i v := by
            intro hh
            have : i ∈ Finset.univ.filter fun i => held b st i v := by simp [hh]
            unfold hold at hz; rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
          have ha : st i = 1 := by
            by_contra ha
            apply hnot
            have e : step b st i = st i := by unfold step; rw [if_neg ha]
            unfold held at hi ⊢; rw [e] at hi; exact hi
          refine ⟨ha, ?_⟩
          rcases hi with ⟨h2, hb⟩ | ⟨h3, hb⟩
          · rw [if_pos h2]; exact hb
          · rw [if_neg (by omega)]; exact hb
        · intro i _ i' _ he
          simp only [Prod.mk.injEq] at he; exact he.1
      omega
    · have hz' : deg b st v = 0 := h2 (Nat.pos_of_ne_zero hz)
      -- no new holders: the holders are unchanged
      have heq : hold b (step b st) v = hold b st v := by
        unfold hold; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold held step
        by_cases ha : st i = 1
        · have hb0 : b i 0 ≠ v := by
            intro e
            have : (i, (0 : Fin 2)) ∈ Finset.univ.filter
                (fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v) := by simp [ha, e]
            unfold deg at hz'; rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
          have hb1 : b i 1 ≠ v := by
            intro e
            have : (i, (1 : Fin 2)) ∈ Finset.univ.filter
                (fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v) := by simp [ha, e]
            unfold deg at hz'; rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
          simp only [ha, if_true]
          split_ifs <;> simp_all
        · simp only [ha, if_false]
      omega
  · -- `v` is heavy: no new holders
    have heq : hold b (step b st) v = hold b st v := by
      unfold hold; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold held step
      by_cases ha : st i = 1
      · simp only [ha, if_true]
        split_ifs with q1 q2
        · constructor
          · rintro (⟨-, e⟩ | ⟨h, -⟩)
            · exact absurd (e ▸ q1) hl
            · omega
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
        · constructor
          · rintro (⟨h, -⟩ | ⟨-, e⟩)
            · omega
            · exact absurd (e ▸ q2) hl
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
        · constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
      · simp only [ha, if_false]
    refine ⟨heq ▸ h1, fun hp => ?_⟩
    have := h2 (heq ▸ hp)
    have := deg_step_le b st v
    omega

theorem inv_init (st : Fin n → ℕ) (h : ∀ i, st i ≤ 1) : Inv b st := by
  intro v
  have : hold b st v = 0 := by
    unfold hold; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hh; unfold held at hh; have := h i; omega
  rw [this]; simp

theorem inv_iter (st : Fin n → ℕ) (h : ∀ i, st i ≤ 1) (L : ℕ) : Inv b (iter b L st) := by
  induction L with
  | zero => exact inv_init b st h
  | succ L ih =>
    unfold iter; rw [Function.iterate_succ_apply']; exact step_inv b ih

/-! ### Convergence -/

def nAct (st : Fin n → ℕ) : ℕ := (Finset.univ.filter fun i => st i = 1).card

/-- Bins touched by a set of edges. -/
def binsOf (F : Finset (Fin n)) : Finset ℕ := F.biUnion fun i => {b i 0, b i 1}

theorem step_nAct (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s) :
    2 * nAct (step b st) ≤ nAct st + 2 * s := by
  classical
  set F := Finset.univ.filter fun i => step b st i = 1 with hF
  have hFa : ∀ i ∈ F, st i = 1 := fun i hi => step_active b (Finset.mem_filter.1 hi).2
  have hheavy : ∀ i ∈ F, 4 ≤ deg b st (b i 0) ∧ 4 ≤ deg b st (b i 1) := by
    intro i hi
    have h1 := (Finset.mem_filter.1 hi).2
    have ha := hFa i hi
    unfold step at h1; rw [if_pos ha] at h1
    split_ifs at h1 with q1 q2 <;> omega
  set B := binsOf b F
  have hB4 : ∀ v ∈ B, 4 ≤ deg b st v := by
    intro v hv
    simp only [B, binsOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
    obtain ⟨i, hi, rfl | rfl⟩ := hv
    · exact (hheavy i hi).1
    · exact (hheavy i hi).2
  -- double counting of active incidences
  set P := Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 with hP
  have hPcard : P.card = 2 * nAct st := by
    have : P = (Finset.univ.filter fun i => st i = 1) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨i, t⟩; simp [P]
    rw [this, Finset.card_product]; simp [nAct]; ring
  have hsum : ∑ v ∈ B, deg b st v ≤ P.card := by
    have : ∑ v ∈ B, deg b st v = (P.filter fun p => b p.1 p.2 ∈ B).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => b p.1 p.2) (t := B)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        unfold deg; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ‹v ∈ B›⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · intro p hp; exact (Finset.mem_filter.1 hp).2
    rw [this]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have h4B : 4 * B.card ≤ ∑ v ∈ B, deg b st v := by
    have := Finset.card_nsmul_le_sum B (deg b st) 4 hB4
    simpa [mul_comm] using this
  have hFG : F.card ≤ B.card + s := hG F hFa
  have : nAct (step b st) = F.card := rfl
  omega

theorem active_iter_le (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s)
    (L : ℕ) (hL : n < 2 ^ L) : nAct (iter b L st) ≤ 2 * s := by
  have hmono : ∀ ℓ i, iter b ℓ st i = 1 → st i = 1 := by
    intro ℓ
    induction ℓ with
    | zero => intro i h; exact h
    | succ ℓ ih =>
      intro i h; unfold iter at h; rw [Function.iterate_succ_apply'] at h
      exact ih i (step_active b h)
  have key : ∀ ℓ, 2 ^ ℓ * nAct (iter b ℓ st) + 2 * s ≤ nAct st + 2 * s * 2 ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [iter]
    | succ ℓ ih =>
      have hs := step_nAct b s (iter b ℓ st) (fun F hF => hG F (fun i hi => hmono ℓ i (hF i hi)))
      have e : iter b (ℓ + 1) st = step b (iter b ℓ st) := by
        unfold iter; rw [Function.iterate_succ_apply']
      rw [e, pow_succ]
      nlinarith [Nat.one_le_two_pow (n := ℓ)]
  have h0 : nAct st ≤ n := by
    unfold nAct
    exact (Finset.card_filter_le _ _).trans (by simp)
  have := key L
  by_contra hc
  push Not at hc
  have : 2 ^ L * (2 * s + 1) ≤ 2 ^ L * nAct (iter b L st) := Nat.mul_le_mul_left _ hc
  nlinarith

end OblivRAMLib.CkPeel

end


-- ===== Solutions.OblivRAMLib.CkLevel =====
section

/-! # OblivRAMLib.CkLevel — one peeling round as a circuit on endpoint records

Record `2i + t` (`t < 2`) is endpoint `t` of element `i`: words `1` side, `2` key, `3` value,
`4` index, `5` bin, `6` state code (`code (st i) t`). One round: key by bin (inactive: `B`),
sort, light flags by a window of `7` keys, key by position, sort back, update states. -/

namespace OblivRAMLib.CkLevel

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel

variable {w : ℕ}

/-- State code of endpoint `t` (`2`: this endpoint holds the element, `3`: the other one). -/
def code (e t : ℕ) : ℕ := if e < 2 then e else if e = 2 + t then 2 else 3

theorem wN_inj {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : wN w a = wN w b ↔ a = b := by
  constructor
  · intro h; have := congrArg Fin.val h; rwa [wN_val ha, wN_val hb] at this
  · rintro rfl; rfl

theorem pos_split {n p : ℕ} (hp : p < 2 * n) : ∃ (i : Fin n) (t : Fin 2), p = 2 * i + t :=
  ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by simp; omega⟩

theorem card_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      (Finset.univ.filter fun x : Fin n × Fin 2 => P (2 * x.1 + x.2)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2 * (x.1 : ℕ) + x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨by have := x.1.2; have := x.2.2; omega, hx⟩
  · intro x _ y _ h
    have h1 : (x.1 : ℕ) = y.1 := by have := x.2.2; have := y.2.2; omega
    have h2 : (x.2 : ℕ) = y.2 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨i, t, rfl⟩ := pos_split hp.1
    exact ⟨(i, t), by simp [hp.2], rfl⟩

/-- Contents of the endpoint records. -/
def LevInv {n : ℕ} (d : ℕ) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ)
    (mem : ℕ → Word w) : Prop :=
  ∀ (i : Fin n) (t : Fin 2),
    mem (cl d (2 * i + t) 1) = wN w t ∧ mem (cl d (2 * i + t) 2) = K i ∧
    mem (cl d (2 * i + t) 3) = V i ∧ mem (cl d (2 * i + t) 4) = wN w i ∧
    mem (cl d (2 * i + t) 5) = wN w (b i t) ∧ mem (cl d (2 * i + t) 6) = wN w (code (st i) t)

def gz : Word w := Word.zero w

/-- `P1`: key = bin if active, else `B`. -/
noncomputable def p1C (d N B : ℕ) : Circuit (Word w) :=
  wpass d 0 N (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then l.getD 1 gz else wN w B)

def heavyB (N p : ℕ) (l : List (Word w)) : Prop :=
  ∃ a < 4, 3 ≤ p + a ∧ p + a < N ∧ l.getD a gz = l.getD 3 gz ∧ l.getD (a + 3) gz = l.getD 3 gz

instance (N p : ℕ) (l : List (Word w)) : Decidable (heavyB N p l) := by
  unfold heavyB; infer_instance

def winSrc (d p : ℕ) : List ℕ := (List.range 7).map fun k => cl d (p + k - 3) 0

/-- `P2`: light flag (word 7) from a window of keys. -/
noncomputable def p2C (d N : ℕ) : Circuit (Word w) :=
  wpass d 7 N (winSrc d) (fun p _ l => if heavyB N p l then gz else wN w 1)

/-- `P3`: key = position `2i + t`. -/
noncomputable def p3C (d N : ℕ) : Circuit (Word w) :=
  wpass d 0 N (fun p => [cl d p 4, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val))

/-- `P4`: state update from the light flags of both endpoints. -/
noncomputable def p4C (d N : ℕ) : Circuit (Word w) :=
  wpass d 6 N (fun p => [cl d (2 * (p / 2)) 7, cl d (2 * (p / 2) + 1) 7])
    (fun p old l => if old = wN w 1 then
      (if l.getD 0 gz = wN w 1 then wN w (if p % 2 = 0 then 2 else 3)
       else if l.getD 1 gz = wN w 1 then wN w (if p % 2 = 1 then 2 else 3) else wN w 1)
      else old)

noncomputable def levC (d n B : ℕ) : Circuit (Word w) :=
  p1C d (2 * n) B ++ sortR d (2 * n) ++ p2C d (2 * n) ++ p3C d (2 * n) ++ sortR d (2 * n) ++
    p4C d (2 * n)

theorem det_levC (d n B : ℕ) : (levC (w := w) d n B).Deterministic := by
  unfold levC p1C p2C p3C p4C
  repeat' first | apply det_append | apply det_wpass | apply det_sortR

theorem arity_levC (d n B : ℕ) : (levC (w := w) d n B).MaxArity 8 := by
  unfold levC p1C p2C p3C p4C
  repeat' first | apply arity_append | apply arity_sortR
  all_goals apply arity_wpass; intro p; simp [winSrc]

theorem cost_levC (d n B : ℕ) : (levC (w := w) d n B).cost ≤
    2 * (10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n)) + 32 * (2 * n) := by
  unfold levC p1C p2C p3C p4C
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then l.getD 1 gz else wN w B) (fun p => by simp)
  have h2 := cost_wpass (w := w) d 7 (2 * n) (winSrc d)
    (fun p _ l => if heavyB (2 * n) p l then gz else wN w 1) (fun p => by simp [winSrc])
  have h3 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 4, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val)) (fun p => by simp)
  have h4 := cost_wpass (w := w) d 6 (2 * n) (fun p => [cl d (2 * (p / 2)) 7, cl d (2 * (p / 2) + 1) 7])
    (fun p old l => if old = wN w 1 then
      (if l.getD 0 gz = wN w 1 then wN w (if p % 2 = 0 then 2 else 3)
       else if l.getD 1 gz = wN w 1 then wN w (if p % 2 = 1 then 2 else 3) else wN w 1)
      else old) (fun p => by simp)
  have h5 := cost_sortR (w := w) d (2 * n)
  linarith

theorem code_lt (e t : ℕ) (he : e ≤ 3) : code e t ≤ 3 := by unfold code; split_ifs <;> omega

theorem code_one (e t : ℕ) (he : e ≤ 3) (ht : t < 2) : code e t = 1 ↔ e = 1 := by
  unfold code; split_ifs <;> omega

theorem level_spec {n : ℕ} (d B : ℕ) (hw : 2 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (mem : ℕ → Word w) (h : LevInv d K V b st mem) :
    LevInv d K V b (step b st) (runD (levC d n B) mem) ∧
      ∀ a, a < d ∨ d + 16 * (2 * n) ≤ a → runD (levC d n B) mem a = mem a := by
  classical
  set N := 2 * n with hN
  have hsm : ∀ m, m ≤ 2 * n + 3 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hpos : ∀ (i : Fin n) (t : Fin 2), 2 * (i : ℕ) + t < N := by
    intro i t; have := i.2; have := t.2; omega
  -- stage 1
  set m1 := runD (p1C (w := w) d N B) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then l.getD 1 gz else wN w B) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← p1C, ← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'; exact f1 _ (fun p' _ => by unfold cl; omega)
  set key1 : ℕ → ℕ := fun p => (m1 (cl d p 0)).val with hkey1
  have hkey1_rec : ∀ (i : Fin n) (t : Fin 2),
      key1 (2 * i + t) = if st i = 1 then b i t else B := by
    intro i t
    obtain ⟨-, -, -, -, h5, h6⟩ := h i t
    simp only [hkey1]; rw [a1 _ (hpos i t), h6, h5]
    have hc := code_lt (st i) t (hst i)
    by_cases hs : st i = 1
    · rw [if_pos ((wN_inj (by omega) (by omega)).2 ((code_one _ _ (hst i) t.2).2 hs)), if_pos hs,
        wN_val (lt_trans (hb i t) hB)]
    · rw [if_neg (fun e => hs ((code_one _ _ (hst i) t.2).1 ((wN_inj (by omega) (by omega)).1 e))),
        if_neg hs, wN_val hB]
  -- stage 2: sort by bin
  set m2 := runD (sortR (w := w) d N) m1 with hm2
  obtain ⟨σ1, s1rec, s1mono, s1fr⟩ := sortR_spec d N m1
  rw [← hm2] at s1rec s1mono s1fr
  set y2 : ℕ → ℕ := fun q => (m2 (cl d q 0)).val with hy2
  have y2m : Mono N y2 := by
    intro a c hac hc; have := s1mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m2 (cl d a 0)).val ≤ (m2 (cl d c 0)).val
    simpa [recR, cl] using this
  have y2k : ∀ q : Fin N, y2 q = key1 (σ1 q) := by
    intro q; simp only [hy2, hkey1]; rw [sortR_word s1rec q 0 (by norm_num)]
  -- stage 3: light flags
  set m3 := runD (p2C (w := w) d N) m2 with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 7 N (winSrc d)
    (fun p _ l => if heavyB N p l then gz else wN w 1) (by norm_num)
    (fun p p' _ _ => by simp only [winSrc, List.mem_map, List.mem_range, cl]; omega) m2
  rw [← p2C, ← hm3] at a3 f3
  have m3o : ∀ p c, c < 16 → c ≠ 7 → m3 (cl d p c) = m2 (cl d p c) := by
    intro p c hc hc'; exact f3 _ (fun p' _ => by unfold cl; omega)
  have hlight : ∀ q, q < N → (m3 (cl d q 7) = wN w 1 ↔ (grp N y2 (y2 q)).card ≤ 3) := by
    intro q hq
    rw [a3 q hq]
    have hl : ∀ k, k < 7 → ((winSrc d q).map m2).getD k gz = m2 (cl d (q + k - 3) 0) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by simp [winSrc]; omega)]
      simp [winSrc]
    have hiff : heavyB N q ((winSrc d q).map m2) ↔ 4 ≤ (grp N y2 (y2 q)).card := by
      rw [win4 y2m hq]
      unfold heavyB
      constructor
      · rintro ⟨a, ha, h1, h2, e1, e2⟩
        rw [hl a (by omega), hl 3 (by omega)] at e1
        rw [hl (a + 3) (by omega), hl 3 (by omega)] at e2
        rw [show q + 3 - 3 = q by omega] at e1 e2
        rw [show q + (a + 3) - 3 = q + a by omega] at e2
        exact ⟨a, by omega, h1, h2, by simp only [hy2]; rw [e1], by simp only [hy2]; rw [e2]⟩
      · rintro ⟨a, ha, h1, h2, e1, e2⟩
        refine ⟨a, by omega, h1, h2, ?_, ?_⟩
        · rw [hl a (by omega), hl 3 (by omega), show q + 3 - 3 = q by omega]
          exact Fin.ext e1
        · rw [hl (a + 3) (by omega), hl 3 (by omega), show q + 3 - 3 = q by omega,
            show q + (a + 3) - 3 = q + a by omega]
          exact Fin.ext e2
    by_cases hh : heavyB N q ((winSrc d q).map m2)
    · rw [if_pos hh]
      have := hiff.1 hh
      constructor
      · intro e; exfalso
        have := congrArg Fin.val e; rw [hsm 1 (by omega)] at this; simp [gz, Word.zero] at this
      · intro; omega
    · rw [if_neg hh]
      have := mt hiff.2 hh
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  -- stage 4: key by position
  set m4 := runD (p3C (w := w) d N) m3 with hm4
  obtain ⟨a4, f4⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 4, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m3
  rw [← p3C, ← hm4] at a4 f4
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a4
  have m4o : ∀ p c, 0 < c → c < 16 → m4 (cl d p c) = m3 (cl d p c) := by
    intro p c hc hc'; exact f4 _ (fun p' _ => by unfold cl; omega)
  -- records of m2 come from `mem`
  have m2w : ∀ (q : Fin N) c, 0 < c → c < 16 → m2 (cl d q c) = mem (cl d (σ1 q) c) := by
    intro q c hc hc'; rw [sortR_word s1rec q c hc', m1o _ _ hc hc']
  have key4 : ∀ q : Fin N, (m4 (cl d q 0)).val = σ1 q := by
    intro q
    rw [a4 q q.2, m3o _ _ (by norm_num) (by norm_num), m3o _ _ (by norm_num) (by norm_num),
      m2w q 4 (by norm_num) (by norm_num), m2w q 1 (by norm_num) (by norm_num)]
    obtain ⟨i, t, he⟩ := pos_split (σ1 q).2
    obtain ⟨h1, -, -, h4, -⟩ := h i t
    rw [he, h1, h4, hsm i (by have := i.2; omega), hsm t (by have := t.2; omega), hsm _ (by
      have := i.2; have := t.2; omega)]
  -- stage 5: sort back
  set m5 := runD (sortR (w := w) d N) m4 with hm5
  obtain ⟨σ2, s2rec, s2mono, s2fr⟩ := sortR_spec d N m4
  rw [← hm5] at s2rec s2mono s2fr
  have hid : ∀ p : Fin N, ((σ1 (σ2 p)) : ℕ) = p := by
    intro p
    have hm5m : Mono N (fun q => (m5 (cl d q 0)).val) := by
      intro a c hac hc; have := s2mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
      simpa [recR, cl] using this
    have := sorted_perm_id (σ2.trans σ1) (x := fun q => q)
      (y := fun q => (m5 (cl d q 0)).val) (fun i => rfl)
      (fun i => by
        simp only [Equiv.trans_apply]; rw [sortR_word s2rec i 0 (by norm_num), key4]) hm5m p p.2
    rw [sortR_word s2rec p 0 (by norm_num), key4] at this
    exact this
  -- words of m5
  have m5w : ∀ (p : Fin N) c, 0 < c → c < 7 → m5 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'
    rw [sortR_word s2rec p c (by omega), m4o _ _ hc (by omega), m3o _ _ (by omega) (by omega),
      m2w _ c hc (by omega), hid]
  have m5l : ∀ (i : Fin n) (t : Fin 2), st i = 1 →
      (m5 (cl d (2 * i + t) 7) = wN w 1 ↔ deg b st (b i t) ≤ 3) := by
    intro i t hs
    set p : Fin N := ⟨2 * i + t, hpos i t⟩
    have e7 : m5 (cl d (2 * i + t) 7) = m3 (cl d (σ2 p) 7) := by
      rw [show 2 * (i : ℕ) + t = (p : ℕ) from rfl, sortR_word s2rec p 7 (by norm_num),
        m4o _ _ (by norm_num) (by norm_num)]
    rw [e7, hlight _ (σ2 p).2, y2k, hid, grp_perm σ1 (fun q => y2k q)]
    have hk : key1 p = b i t := by rw [show (p : ℕ) = 2 * i + t from rfl, hkey1_rec, if_pos hs]
    rw [hk, grp, card_pos]
    unfold deg
    have : (Finset.univ.filter fun x : Fin n × Fin 2 => key1 (2 * x.1 + x.2) = b i t) =
        (Finset.univ.filter fun x : Fin n × Fin 2 => st x.1 = 1 ∧ b x.1 x.2 = b i t) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkey1_rec]
      split_ifs with hx
      · simp [hx]
      · simp only [hx, false_and, iff_false]; have := hb i t; omega
    rw [this]
  -- stage 6: state update
  set m6 := runD (p4C (w := w) d N) m5 with hm6
  obtain ⟨a6, f6⟩ := wpass_spec (w := w) d 6 N
    (fun p => [cl d (2 * (p / 2)) 7, cl d (2 * (p / 2) + 1) 7])
    (fun p old l => if old = wN w 1 then
      (if l.getD 0 gz = wN w 1 then wN w (if p % 2 = 0 then 2 else 3)
       else if l.getD 1 gz = wN w 1 then wN w (if p % 2 = 1 then 2 else 3) else wN w 1)
      else old) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m5
  rw [← p4C, ← hm6] at a6 f6
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a6
  have m6o : ∀ p c, c < 16 → c ≠ 6 → m6 (cl d p c) = m5 (cl d p c) := by
    intro p c hc hc'; exact f6 _ (fun p' _ => by unfold cl; omega)
  have hrun : runD (levC d n B) mem = m6 := by
    unfold levC; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨fun i t => ?_, fun a ha => ?_⟩
  · set p : Fin N := ⟨2 * i + t, hpos i t⟩
    have hp : (2 * (i : ℕ) + t) = (p : ℕ) := rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 1 (by norm_num) (by norm_num), ← hp, h1]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 2 (by norm_num) (by norm_num), ← hp, h2]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 3 (by norm_num) (by norm_num), ← hp, h3]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 4 (by norm_num) (by norm_num), ← hp, h4]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 5 (by norm_num) (by norm_num), ← hp, h5]
    · rw [a6 _ (hpos i t), m5w p 6 (by norm_num) (by norm_num), ← hp, h6]
      have hd2 : (2 * (i : ℕ) + t) / 2 = i := by have := t.2; omega
      have hm2 : (2 * (i : ℕ) + t) % 2 = t := by have := t.2; omega
      rw [hd2, hm2]
      have hc3 := code_lt (st i) t (hst i)
      by_cases hs : st i = 1
      · have hc1 : code (st i) t = 1 := (code_one _ _ (hst i) t.2).2 hs
        rw [hc1, if_pos rfl]
        have l0 := m5l i 0 hs
        have l1 := m5l i 1 hs
        simp only [Fin.val_zero, Fin.val_one, add_zero] at l0 l1
        have ht := t.2
        unfold step; rw [if_pos hs]
        by_cases q0 : deg b st (b i 0) ≤ 3
        · rw [if_pos (l0.2 q0), if_pos q0]
          congr 1; unfold code; split_ifs <;> omega
        · rw [if_neg (fun e => q0 (l0.1 e)), if_neg q0]
          by_cases q1 : deg b st (b i 1) ≤ 3
          · rw [if_pos (l1.2 q1), if_pos q1]
            congr 1; unfold code; split_ifs <;> omega
          · rw [if_neg (fun e => q1 (l1.1 e)), if_neg q1]
            simp [code]
      · have hne : wN w (code (st i) t) ≠ wN w 1 := by
          intro e
          exact hs ((code_one _ _ (hst i) t.2).1 ((wN_inj (by omega) (by omega)).1 e))
        rw [if_neg hne]
        unfold step; rw [if_neg hs]
  · have e1 : m6 a = m5 a := f6 a (fun p hp => by unfold cl; omega)
    have e2 : m5 a = m4 a := s2fr a ha
    have e3 : m4 a = m3 a := f4 a (fun p hp => by unfold cl; omega)
    have e4 : m3 a = m2 a := f3 a (fun p hp => by unfold cl; omega)
    have e5 : m2 a = m1 a := s1fr a ha
    have e6 : m1 a = mem a := f1 a (fun p hp => by unfold cl; omega)
    rw [e1, e2, e3, e4, e5, e6]
end OblivRAMLib.CkLevel
end


-- ===== Solutions.OblivRAMLib.CkRoute =====
section

/-! # OblivRAMLib.CkRoute — sort-based routing of selected records to output slots

Records `p < N1` at base `d`. A key pass sets word `0` to `κ (words 6,7,5,4)`: `2b` for a record
selected for slot `b < P` (at most one per slot), `2b + 1` for the placeholder of slot `b`
(exactly one per slot), `2P` otherwise. Sort, mark placeholders preceded by their record, junk
them, sort again (`CExt.core`), then write slot `b` (4 cells from `outT b`): flag `1` iff a
record was selected for it, followed by words `2, 3, 4` of that record. -/

namespace OblivRAMLib.CkRoute

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel

variable {w : ℕ}

noncomputable def keyC (d N1 : ℕ) (κ : List (Word w) → Word w) : Circuit (Word w) :=
  wpass d 0 N1 (fun p => [cl d p 6, cl d p 7, cl d p 5, cl d p 4]) (fun _ _ l => κ l)

noncomputable def markC (d N1 P : ℕ) : Circuit (Word w) :=
  wpass d 8 N1 (fun p => [cl d (p - 1) 0, cl d p 0]) (fun p _ l =>
    if 1 ≤ p ∧ (l.getD 0 gz).val % 2 = 0 ∧ (l.getD 0 gz).val < 2 * P ∧
      (l.getD 1 gz).val = (l.getD 0 gz).val + 1 then wN w 1 else gz)

noncomputable def applyC (d N1 P : ℕ) : Circuit (Word w) :=
  wpass d 0 N1 (fun p => [cl d p 8]) (fun _ v l => if l.getD 0 gz = wN w 1 then wN w (2 * P) else v)

def outG (d P : ℕ) (outT : ℕ → ℕ) (g : ℕ) : CG (Word w) where
  t := outT (g / 4) + g % 4
  src := [cl d (g / 4) (if g % 4 = 0 then 0 else g % 4 + 1)]
  φ := fun _ l => if g % 4 = 0 then
      (if (l.headD gz).val % 2 = 0 ∧ (l.headD gz).val < 2 * P then wN w 1 else gz)
    else l.headD gz

noncomputable def outC (d P : ℕ) (outT : ℕ → ℕ) : Circuit (Word w) :=
  passC ((List.range (4 * P)).map (outG d P outT))

noncomputable def routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) :
    Circuit (Word w) :=
  keyC d N1 κ ++ sortR d N1 ++ markC d N1 P ++ applyC d N1 P ++ sortR d N1 ++ outC d P outT

theorem det_routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) :
    (routeC d N1 P κ outT).Deterministic := by
  unfold routeC keyC markC applyC outC
  repeat' first | apply det_append | apply det_wpass | apply det_sortR | apply det_passC

theorem arity_routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) :
    (routeC d N1 P κ outT).MaxArity 8 := by
  unfold routeC keyC markC applyC outC
  repeat' first | apply arity_append | apply arity_sortR
  all_goals first
    | (apply arity_wpass; intro p; simp)
    | (apply arity_passC; intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [outG])

theorem cost_routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) :
    (routeC d N1 P κ outT).cost ≤ 2 * (10 ^ 66 * N1 * Nat.clog 2 N1) + 24 * N1 + 8 * P := by
  unfold routeC keyC markC applyC outC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 0 N1 (fun p => [cl d p 6, cl d p 7, cl d p 5, cl d p 4])
    (fun _ _ l => κ l) (fun p => by simp)
  have h2 := cost_wpass (w := w) d 8 N1 (fun p => [cl d (p - 1) 0, cl d p 0]) (fun p _ l =>
    if 1 ≤ p ∧ (l.getD 0 gz).val % 2 = 0 ∧ (l.getD 0 gz).val < 2 * P ∧
      (l.getD 1 gz).val = (l.getD 0 gz).val + 1 then wN w 1 else gz) (fun p => by simp)
  have h3 := cost_wpass (w := w) d 0 N1 (fun p => [cl d p 8])
    (fun _ v l => if l.getD 0 gz = wN w 1 then wN w (2 * P) else v) (fun p => by simp)
  have h4 := cost_passC (W := Word w) ((List.range (4 * P)).map (outG d P outT)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [outG])
  simp only [List.length_map, List.length_range] at h4
  have h5 := cost_sortR (w := w) d N1
  linarith

theorem route_spec (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ)
    (hw : 2 * P + 2 ≤ 2 ^ w) (hPN : P ≤ N1)
    (hout1 : ∀ b c b' c', b < P → c < 4 → b' < P → c' < 4 → outT b + c = outT b' + c' →
      b = b' ∧ c = c')
    (hout2 : ∀ b c, b < P → c < 4 → outT b + c < d)
    (mem : ℕ → Word w) (x : ℕ → ℕ)
    (hx : ∀ p < N1, x p = (κ [mem (cl d p 6), mem (cl d p 7), mem (cl d p 5), mem (cl d p 4)]).val)
    (hA : ∀ i < P, Ex N1 (· = 2 * i + 1) x ∧ AtMost N1 (· = 2 * i + 1) x)
    (hB : ∀ i < P, AtMost N1 (· = 2 * i) x)
    (hC : ∀ p < N1, x p ≤ 2 * P) :
    (∃ τ : Equiv.Perm (Fin N1), ∀ (p : Fin N1) c, 0 < c → c < 8 →
        runD (routeC d N1 P κ outT) mem (cl d p c) = mem (cl d (τ p) c)) ∧
      (∀ b < P, (runD (routeC d N1 P κ outT) mem (outT b) = wN w 1 ↔ ∃ p < N1, x p = 2 * b) ∧
        (runD (routeC d N1 P κ outT) mem (outT b) = wN w 1 ∨
          runD (routeC d N1 P κ outT) mem (outT b) = gz)) ∧
      (∀ b < P, ∀ p < N1, x p = 2 * b → ∀ c, 1 ≤ c → c < 4 →
        runD (routeC d N1 P κ outT) mem (outT b + c) = mem (cl d p (c + 1))) ∧
      (∀ a, (a < d ∨ d + 16 * N1 ≤ a) → (∀ b < P, ∀ c < 4, outT b + c ≠ a) →
        runD (routeC d N1 P κ outT) mem a = mem a) := by
  classical
  have hpow : ∀ m, m ≤ 2 * P + 1 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hone_ne : wN w 1 ≠ (gz : Word w) := by
    intro h; have := congrArg Fin.val h; rw [hpow 1 (by omega)] at this
    simp [gz, OblivCircuit.Word.zero] at this
  set m1 := runD (keyC (w := w) d N1 κ) mem with hm1
  set m2 := runD (sortR (w := w) d N1) m1 with hm2
  set m3 := runD (markC (w := w) d N1 P) m2 with hm3
  set m4 := runD (applyC (w := w) d N1 P) m3 with hm4
  set m5 := runD (sortR (w := w) d N1) m4 with hm5
  set m6 := runD (outC (w := w) d P outT) m5 with hm6
  have hrun : runD (routeC d N1 P κ outT) mem = m6 := by
    unfold routeC; simp only [runD_append]; rfl
  rw [hrun]
  -- stage 1
  obtain ⟨k1, k2⟩ := wpass_spec (w := w) d 0 N1 (fun p => [cl d p 6, cl d p 7, cl d p 5, cl d p 4])
    (fun _ _ l => κ l) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← keyC, ← hm1] at k1 k2
  simp only [List.map_cons, List.map_nil] at k1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'; exact k2 _ (fun p' _ => by unfold cl; omega)
  have hx1 : ∀ p < N1, (m1 (cl d p 0)).val = x p := by intro p hp; rw [k1 p hp, hx p hp]
  -- stage 2
  obtain ⟨σ1, s1rec, s1mono, s1fr⟩ := sortR_spec d N1 m1
  rw [← hm2] at s1rec s1mono s1fr
  set y : ℕ → ℕ := fun r => (m2 (cl d r 0)).val with hy
  have hyP : PermOn N1 x y := ⟨σ1, fun i => by
    show (m2 (cl d i 0)).val = x (σ1 i)
    rw [sortR_word s1rec i 0 (by norm_num), hx1 _ (σ1 i).2]⟩
  have hym : ∀ a b, a ≤ b → b < N1 → y a ≤ y b := by
    intro a b hab hb
    have := s1mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [recR, cl, hy] using this
  -- stages 3, 4
  obtain ⟨mk1, mk2⟩ := wpass_spec (w := w) d 8 N1 (fun p => [cl d (p - 1) 0, cl d p 0]) (fun p _ l =>
    if 1 ≤ p ∧ (l.getD 0 gz).val % 2 = 0 ∧ (l.getD 0 gz).val < 2 * P ∧
      (l.getD 1 gz).val = (l.getD 0 gz).val + 1 then wN w 1 else gz) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m2
  rw [← markC, ← hm3] at mk1 mk2
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at mk1
  obtain ⟨ap1, ap2⟩ := wpass_spec (w := w) d 0 N1 (fun p => [cl d p 8])
    (fun _ v l => if l.getD 0 gz = wN w 1 then wN w (2 * P) else v) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m3
  rw [← applyC, ← hm4] at ap1 ap2
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at ap1
  have m3o : ∀ p c, c < 16 → c ≠ 8 → m3 (cl d p c) = m2 (cl d p c) := by
    intro p c hc hc'; exact mk2 _ (fun p' _ => by unfold cl; omega)
  have m4o : ∀ p c, 0 < c → c < 16 → m4 (cl d p c) = m3 (cl d p c) := by
    intro p c hc hc'; exact ap2 _ (fun p' _ => by unfold cl; omega)
  have hz : ∀ r < N1, (m4 (cl d r 0)).val = markF P y r := by
    intro r hr
    rw [ap1 r hr, mk1 r hr]
    by_cases hc : 1 ≤ r ∧ (m2 (cl d (r - 1) 0)).val % 2 = 0 ∧ (m2 (cl d (r - 1) 0)).val < 2 * P ∧
        (m2 (cl d r 0)).val = (m2 (cl d (r - 1) 0)).val + 1
    · rw [if_pos hc, if_pos rfl, hpow _ (by omega)]
      simp only [markF, hy]; rw [if_pos ⟨by omega, hc.2⟩]
    · rw [if_neg hc, if_neg hone_ne.symm, m3o _ _ (by norm_num) (by norm_num)]
      simp only [markF, hy]; rw [if_neg (fun h' => hc ⟨by omega, h'.2⟩)]
  -- stage 5
  obtain ⟨σ2, s2rec, s2mono, s2fr⟩ := sortR_spec d N1 m4
  rw [← hm5] at s2rec s2mono s2fr
  set u : ℕ → ℕ := fun r => (m5 (cl d r 0)).val with hu
  have huP : PermOn N1 (markF P y) u := ⟨σ2, fun i => by
    show (m5 (cl d i 0)).val = markF P y (σ2 i)
    rw [sortR_word s2rec i 0 (by norm_num), hz _ (σ2 i).2]⟩
  have hum : ∀ a b, a ≤ b → b < N1 → u a ≤ u b := by
    intro a b hab hb
    have := s2mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [recR, cl, hu] using this
  set S : ℕ → Prop := fun i => Ex N1 (· = 2 * i) x
  have hcore := core N1 P hPN x y u S hA (fun i hi => ⟨Iff.rfl, hB i hi⟩) hC hyP hym huP hum
  -- words of m5 come from mem
  have m5w : ∀ (p : Fin N1) c, 0 < c → c < 8 →
      m5 (cl d p c) = mem (cl d (σ1 (σ2 p)) c) := by
    intro p c hc hc'
    rw [sortR_word s2rec p c (by omega), m4o _ _ hc (by omega), m3o _ _ (by omega) (by omega),
      sortR_word s1rec _ c (by omega), m1o _ _ hc (by omega)]
  -- stage 6
  obtain ⟨o1, o2⟩ := pass_range (4 * P) (outG (w := w) d P outT)
    (fun g g' hg hg' h => by
      simp only [outG] at h
      have := hout1 _ _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)) (by omega)
        (Nat.mod_lt _ (by norm_num)) h
      omega)
    (fun g g' hg hg' => by
      simp only [outG, List.mem_singleton]
      have := hout2 (g / 4) (g % 4) (by omega) (Nat.mod_lt _ (by norm_num))
      unfold cl; omega) m5
  rw [← outC, ← hm6] at o1 o2
  simp only [outG, List.map_cons, List.map_nil, List.headD_cons] at o1
  have hm6r : ∀ p c, c < 16 → m6 (cl d p c) = m5 (cl d p c) := by
    intro p c hc
    apply o2
    intro g hg
    simp only [outG]
    have := hout2 (g / 4) (g % 4) (by omega) (Nat.mod_lt _ (by norm_num))
    unfold cl; omega
  have hflag : ∀ b < P, m6 (outT b) = if u b % 2 = 0 ∧ u b < 2 * P then wN w 1 else gz := by
    intro b hb
    have := o1 (4 * b) (by omega)
    rw [show 4 * b / 4 = b by omega, show 4 * b % 4 = 0 by omega, Nat.add_zero] at this
    rw [this]; simp [hu]
  have hdat : ∀ b < P, ∀ c, 1 ≤ c → c < 4 → m6 (outT b + c) = m5 (cl d b (c + 1)) := by
    intro b hb c hc hc'
    have := o1 (4 * b + c) (by omega)
    rw [show (4 * b + c) / 4 = b by omega, show (4 * b + c) % 4 = c by omega] at this
    rw [this, if_neg (by omega), if_neg (by omega)]
  refine ⟨⟨σ2.trans σ1, fun p c hc hc' => ?_⟩, fun b hb => ?_, fun b hb p hp hxp c hc hc' => ?_,
    fun a ha hna => ?_⟩
  · rw [hm6r _ _ (by omega), m5w p c hc hc']; rfl
  · rw [hflag b hb]
    have hb' := hcore b hb
    constructor
    · constructor
      · intro h
        split_ifs at h with hc
        · rcases hb' with ⟨h1, hS⟩ | ⟨h1, _⟩
          · exact hS
          · omega
        · exact absurd h hone_ne.symm
      · intro hS
        rcases hb' with ⟨h1, _⟩ | ⟨_, hnS⟩
        · rw [if_pos ⟨by omega, by omega⟩]
        · exact absurd hS hnS
    · split_ifs
      · left; rfl
      · right; rfl
  · rw [hdat b hb c hc hc']
    have hbN : b < N1 := by omega
    rcases hcore b hb with ⟨h1, _⟩ | ⟨_, hnS⟩
    · -- position `b` of m5 holds the record with key `2b`
      have hzq : markF P y (σ2 ⟨b, hbN⟩) = 2 * b := by
        rw [← hz _ (σ2 ⟨b, hbN⟩).2, ← sortR_word s2rec ⟨b, hbN⟩ 0 (by norm_num)]; exact h1
      have hyq : y (σ2 ⟨b, hbN⟩) = 2 * b := by
        unfold markF at hzq; split_ifs at hzq <;> omega
      have hxq : x (σ1 (σ2 ⟨b, hbN⟩)) = 2 * b := by
        rw [← hx1 _ (σ1 _).2, ← sortR_word s1rec _ 0 (by norm_num)]; exact hyq
      have huniq := (hB b hb) _ _ (σ1 (σ2 ⟨b, hbN⟩)).2 hp hxq hxp
      rw [show b = ((⟨b, hbN⟩ : Fin N1) : ℕ) from rfl, m5w _ (c + 1) (by omega) (by omega), huniq]
    · exact absurd ⟨p, hp, hxp⟩ hnS
  · have e1 : m6 a = m5 a := o2 a (fun g hg => by
      simp only [outG]; exact hna _ (by omega) _ (Nat.mod_lt _ (by norm_num)))
    rw [e1, s2fr a ha, ap2 a (fun p _ => by unfold cl; omega), mk2 a (fun p _ => by unfold cl; omega),
      s1fr a ha, k2 a (fun p _ => by unfold cl; omega)]

end OblivRAMLib.CkRoute

end


-- ===== Solutions.OblivRAMLib.CkStash =====
section

/-! # OblivRAMLib.CkStash — the stash stage and the rank stage of the placement

* `stC`: key `0` for active side-`0` records, else `1`; sort; copy the first `sp` records to the
  stash slots `S0 + 4p` (flag `1` iff key `0`).
* `rkC`: key = bin for holders (`code = 2`), else `B`; sort; word `7` := rank in the bin group. -/

namespace OblivRAMLib.CkStash

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkPeel

variable {w : ℕ}

noncomputable def st1C (d N : ℕ) : Circuit (Word w) :=
  wpass d 0 N (fun p => [cl d p 6, cl d p 1])
    (fun _ _ l => if l.getD 0 gz = wN w 1 ∧ l.getD 1 gz = wN w 0 then gz else wN w 1)

def stG (d S0 : ℕ) (g : ℕ) : CG (Word w) where
  t := S0 + g
  src := [cl d (g / 4) (if g % 4 = 0 then 0 else g % 4 + 1)]
  φ := fun _ l => if g % 4 = 0 then (if (l.headD gz).val = 0 then wN w 1 else gz) else l.headD gz

noncomputable def st3C (d sp S0 : ℕ) : Circuit (Word w) :=
  passC ((List.range (4 * sp)).map (stG d S0))

noncomputable def stC (d n sp S0 : ℕ) : Circuit (Word w) :=
  st1C d (2 * n) ++ sortR d (2 * n) ++ st3C d sp S0

theorem det_stC (d n sp S0 : ℕ) : (stC (w := w) d n sp S0).Deterministic := by
  unfold stC st1C st3C
  repeat' first | apply det_append | apply det_wpass | apply det_sortR | apply det_passC

theorem arity_stC (d n sp S0 : ℕ) : (stC (w := w) d n sp S0).MaxArity 8 := by
  unfold stC st1C st3C
  repeat' first | apply arity_append | apply arity_sortR
  all_goals first
    | (apply arity_wpass; intro p; simp)
    | (apply arity_passC; intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [stG])

theorem cost_stC (d n sp S0 : ℕ) : (stC (w := w) d n sp S0).cost ≤
    10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 8 * (2 * n) + 8 * sp := by
  unfold stC st1C st3C
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 6, cl d p 1])
    (fun _ _ l => if l.getD 0 gz = wN w 1 ∧ l.getD 1 gz = wN w 0 then gz else wN w 1)
    (fun p => by simp)
  have h4 := cost_passC (W := Word w) ((List.range (4 * sp)).map (stG d S0)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [stG])
  simp only [List.length_map, List.length_range] at h4
  have h5 := cost_sortR (w := w) d (2 * n)
  linarith

theorem gz_val : (gz : Word w).val = 0 := rfl

theorem st_spec {n : ℕ} (d sp S0 : ℕ) (hw : 2 * n + 4 ≤ 2 ^ w) (hsp : sp ≤ 2 * n)
    (hS0 : S0 + 4 * sp ≤ d)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3)
    (mem : ℕ → Word w) (h : LevInv d K V b st mem) :
    (∃ τ : Equiv.Perm (Fin (2 * n)), ∀ (p : Fin (2 * n)) c, 0 < c → c < 16 →
        runD (stC d n sp S0) mem (cl d p c) = mem (cl d (τ p) c)) ∧
      (∀ p < sp, runD (stC d n sp S0) mem (S0 + 4 * p) = wN w 1 ∨
        runD (stC d n sp S0) mem (S0 + 4 * p) = gz) ∧
      (∀ p < sp, runD (stC d n sp S0) mem (S0 + 4 * p) = wN w 1 → ∃ i : Fin n, st i = 1 ∧
        runD (stC d n sp S0) mem (S0 + 4 * p + 1) = K i ∧
        runD (stC d n sp S0) mem (S0 + 4 * p + 2) = V i ∧
        runD (stC d n sp S0) mem (S0 + 4 * p + 3) = wN w i) ∧
      (nAct st ≤ sp → ∀ i : Fin n, st i = 1 → ∃ p < sp,
        runD (stC d n sp S0) mem (S0 + 4 * p) = wN w 1 ∧
        runD (stC d n sp S0) mem (S0 + 4 * p + 3) = wN w i) ∧
      (∀ p p', p < sp → p' < sp → runD (stC d n sp S0) mem (S0 + 4 * p) = wN w 1 →
        runD (stC d n sp S0) mem (S0 + 4 * p') = wN w 1 →
        runD (stC d n sp S0) mem (S0 + 4 * p + 3) = runD (stC d n sp S0) mem (S0 + 4 * p' + 3) →
        p = p') ∧
      (∀ a, (a < S0 ∨ S0 + 4 * sp ≤ a) → (a < d ∨ d + 16 * (2 * n) ≤ a) →
        runD (stC d n sp S0) mem a = mem a) := by
  classical
  set N := 2 * n with hN
  have hsm : ∀ m, m ≤ 2 * n + 3 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hone_ne : wN w 1 ≠ (gz : Word w) := by
    intro e; have := congrArg Fin.val e; rw [hsm 1 (by omega), gz_val] at this; omega
  have hpos : ∀ (i : Fin n) (t : Fin 2), 2 * (i : ℕ) + t < N := by
    intro i t; have := i.2; have := t.2; omega
  set m1 := runD (st1C (w := w) d N) mem with hm1
  set m2 := runD (sortR (w := w) d N) m1 with hm2
  set m3 := runD (st3C (w := w) d sp S0) m2 with hm3
  have hrun : runD (stC d n sp S0) mem = m3 := by unfold stC; simp only [runD_append]; rfl
  rw [hrun]
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 6, cl d p 1])
    (fun _ _ l => if l.getD 0 gz = wN w 1 ∧ l.getD 1 gz = wN w 0 then gz else wN w 1) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← st1C, ← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'; exact f1 _ (fun p' _ => by unfold cl; omega)
  -- key of record (i, t): 0 iff active side 0
  have hk1 : ∀ (i : Fin n) (t : Fin 2), (m1 (cl d (2 * i + t) 0)).val =
      if st i = 1 ∧ (t : ℕ) = 0 then 0 else 1 := by
    intro i t
    obtain ⟨h1, -, -, -, -, h6⟩ := h i t
    rw [a1 _ (hpos i t), h6, h1]
    have hc := code_one (st i) t (hst i) t.2
    have hc3 := code_lt (st i) t (hst i)
    by_cases q : st i = 1 ∧ (t : ℕ) = 0
    · rw [if_pos ⟨by rw [hc.2 q.1], by rw [q.2]⟩, if_pos q, gz_val]
    · rw [if_neg, if_neg q, hsm 1 (by omega)]
      rintro ⟨e1, e2⟩
      apply q
      refine ⟨hc.1 ((wN_inj (by omega) (by omega)).1 e1), ?_⟩
      have := (wN_inj (w := w) (a := t) (b := 0) (by have := t.2; omega) (by omega)).1 e2
      exact this
  obtain ⟨σ, s1rec, s1mono, s1fr⟩ := sortR_spec d N m1
  rw [← hm2] at s1rec s1mono s1fr
  set y : ℕ → ℕ := fun q => (m2 (cl d q 0)).val with hy
  have hym : Mono N y := by
    intro a c hac hc; have := s1mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m2 (cl d a 0)).val ≤ (m2 (cl d c 0)).val
    simpa [recR, cl] using this
  have m2w : ∀ (q : Fin N) c, c < 16 → m2 (cl d q c) = m1 (cl d (σ q) c) :=
    fun q c hc => sortR_word s1rec q c hc
  have hy01 : ∀ q : Fin N, y q = 0 ∨ y q = 1 := by
    intro q
    obtain ⟨i, t, he⟩ := pos_split (σ q).2
    show (m2 (cl d q 0)).val = 0 ∨ (m2 (cl d q 0)).val = 1
    rw [m2w q 0 (by norm_num), he, hk1]; split_ifs <;> simp
  -- stash output pass
  obtain ⟨o1, o2⟩ := pass_range (4 * sp) (stG (w := w) d S0)
    (fun g g' hg hg' e => by simp only [stG] at e; omega)
    (fun g g' hg hg' => by simp only [stG, List.mem_singleton]; unfold cl; omega) m2
  rw [← st3C, ← hm3] at o1 o2
  simp only [stG, List.map_cons, List.map_nil, List.headD_cons] at o1
  have m3r : ∀ p c, m3 (cl d p c) = m2 (cl d p c) := by
    intro p c; apply o2; intro g hg; simp only [stG]; unfold cl; omega
  have hflag : ∀ p < sp, m3 (S0 + 4 * p) = if y p = 0 then wN w 1 else gz := by
    intro p hp
    have := o1 (4 * p) (by omega)
    simp only [show 4 * p / 4 = p by omega, show 4 * p % 4 = 0 by omega] at this
    rw [this]; simp [hy]
  have hdat : ∀ p < sp, ∀ c, 1 ≤ c → c < 4 → m3 (S0 + 4 * p + c) = m2 (cl d p (c + 1)) := by
    intro p hp c hc hc'
    have := o1 (4 * p + c) (by omega)
    rw [show (4 * p + c) / 4 = p by omega, show (4 * p + c) % 4 = c by omega, if_neg (by omega),
      if_neg (by omega)] at this
    rw [← this]; ring_nf
  -- the record at a sorted position with key 0
  have hrec0 : ∀ q : Fin N, y q = 0 → ∃ i : Fin n, st i = 1 ∧ (σ q : ℕ) = 2 * i := by
    intro q hq
    obtain ⟨i, t, he⟩ := pos_split (σ q).2
    have : (m1 (cl d (σ q) 0)).val = 0 := by rw [← m2w q 0 (by norm_num)]; exact hq
    rw [he, hk1] at this
    split_ifs at this with hc
    · exact ⟨i, hc.1, by rw [he, hc.2]; ring⟩
  refine ⟨⟨σ, fun p c hc hc' => by rw [m3r, m2w p c hc', m1o _ _ hc hc']⟩, fun p hp => ?_,
    fun p hp hf => ?_, fun hA i hi => ?_, fun p p' hp hp' hf hf' he => ?_, fun a ha ha' => ?_⟩
  · rw [hflag p hp]; split_ifs
    · left; rfl
    · right; rfl
  · rw [hflag p hp] at hf
    have hy0 : y p = 0 := by by_contra hc; rw [if_neg hc] at hf; exact hone_ne hf.symm
    obtain ⟨i, hi, he⟩ := hrec0 ⟨p, by omega⟩ hy0
    obtain ⟨-, h2, h3, h4, -⟩ := h i 0
    simp only [Fin.val_zero, add_zero] at h2 h3 h4
    refine ⟨i, hi, ?_, ?_, ?_⟩
    · rw [hdat p hp 1 (by norm_num) (by norm_num), show p = ((⟨p, by omega⟩ : Fin N) : ℕ) from rfl,
        m2w _ 2 (by norm_num), m1o _ _ (by norm_num) (by norm_num), he, h2]
    · rw [hdat p hp 2 (by norm_num) (by norm_num), show p = ((⟨p, by omega⟩ : Fin N) : ℕ) from rfl,
        m2w _ 3 (by norm_num), m1o _ _ (by norm_num) (by norm_num), he, h3]
    · rw [hdat p hp 3 (by norm_num) (by norm_num), show p = ((⟨p, by omega⟩ : Fin N) : ℕ) from rfl,
        m2w _ 4 (by norm_num), m1o _ _ (by norm_num) (by norm_num), he, h4]
  · -- the record (i, 0) sits in the key-0 prefix, of length `nAct st`
    set q := σ.symm ⟨2 * i, by have := i.2; omega⟩
    have hq : (σ q : ℕ) = 2 * i := by simp [q]
    have hyq : y q = 0 := by
      show (m2 (cl d q 0)).val = 0
      rw [m2w q 0 (by norm_num), hq]
      have := hk1 i 0; simp only [Fin.val_zero, add_zero] at this; rw [this]; simp [hi]
    have hcnt : (grp N y 0).card = nAct st := by
      have hx : ∀ j : Fin N, y j = (m1 (cl d (σ j) 0)).val := fun j => by
        show (m2 (cl d j 0)).val = _; rw [m2w j 0 (by norm_num)]
      rw [grp_perm σ (x := fun p => (m1 (cl d p 0)).val) hx 0]
      unfold grp; rw [card_pos]; unfold nAct
      symm
      apply Finset.card_bij (fun i _ => (i, (0 : Fin 2)))
      · intro i hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        have := hk1 i 0; simp only [Fin.val_zero, add_zero] at this ⊢; rw [this]; simp [hi']
      · intro i _ i' _ e; simpa using e
      · rintro ⟨i', t'⟩ hx'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        rw [hk1] at hx'
        split_ifs at hx' with hc
        refine ⟨i', by simp [hc.1], ?_⟩
        simp only [Prod.mk.injEq, true_and]; exact Fin.ext hc.2.symm
    have hpre : (q : ℕ) < nAct st := by
      have := grp_card_ge N y 0 0 (q + 1) (by omega) (fun r _ hr => by
        have := hym r q (by omega) q.2; omega)
      omega
    refine ⟨q, by omega, ?_, ?_⟩
    · rw [hflag q (by omega), if_pos hyq]
    · rw [hdat q (by omega) 3 (by norm_num) (by norm_num), m2w q 4 (by norm_num),
        m1o _ _ (by norm_num) (by norm_num), hq]
      have := (h i 0).2.2.2.1; simpa using this
  · rw [hflag p hp] at hf; rw [hflag p' hp'] at hf'
    have hy0 : y p = 0 := by by_contra hc; rw [if_neg hc] at hf; exact hone_ne hf.symm
    have hy0' : y p' = 0 := by by_contra hc; rw [if_neg hc] at hf'; exact hone_ne hf'.symm
    obtain ⟨i, -, he1⟩ := hrec0 ⟨p, by omega⟩ hy0
    obtain ⟨i', -, he2⟩ := hrec0 ⟨p', by omega⟩ hy0'
    have v1 : m3 (S0 + 4 * p + 3) = wN w i := by
      rw [hdat p hp 3 (by norm_num) (by norm_num), show p = ((⟨p, by omega⟩ : Fin N) : ℕ) from rfl,
        m2w _ 4 (by norm_num), m1o _ _ (by norm_num) (by norm_num), he1]
      have := (h i 0).2.2.2.1; simpa using this
    have v2 : m3 (S0 + 4 * p' + 3) = wN w i' := by
      rw [hdat p' hp' 3 (by norm_num) (by norm_num), show p' = ((⟨p', by omega⟩ : Fin N) : ℕ) from rfl,
        m2w _ 4 (by norm_num), m1o _ _ (by norm_num) (by norm_num), he2]
      have := (h i' 0).2.2.2.1; simpa using this
    rw [v1, v2] at he
    have hii : (i : ℕ) = i' := (wN_inj (by have := i.2; omega) (by have := i'.2; omega)).1 he
    have : σ ⟨p, by omega⟩ = σ ⟨p', by omega⟩ := Fin.ext (by rw [he1, he2, hii])
    simpa using congrArg Fin.val (σ.injective this)
  · have e1 : m3 a = m2 a := o2 a (fun g hg => by simp only [stG]; omega)
    rw [e1, s1fr a ha', f1 a (fun p _ => by unfold cl; omega)]

end OblivRAMLib.CkStash

end


-- ===== Solutions.OblivRAMLib.CkRank =====
section

/-! # OblivRAMLib.CkRank — rank of each holder inside its bin group -/

namespace OblivRAMLib.CkRank

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkPeel

variable {w : ℕ}

/-- Records at positions `p < 2n` are the endpoint records `τ p`, up to words `0, 7, 8…`. -/
def PermInv {n : ℕ} (d : ℕ) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ)
    (mem : ℕ → Word w) : Prop :=
  ∃ τ : Equiv.Perm (Fin (2 * n)), ∀ (p : Fin (2 * n)) (i : Fin n) (t : Fin 2),
    (τ p : ℕ) = 2 * i + t →
      mem (cl d p 1) = wN w t ∧ mem (cl d p 2) = K i ∧ mem (cl d p 3) = V i ∧
      mem (cl d p 4) = wN w i ∧ mem (cl d p 5) = wN w (b i t) ∧
      mem (cl d p 6) = wN w (code (st i) t)

theorem permInv_of_perm {n : ℕ} {d : ℕ} {K V : Fin n → Word w} {b : Fin n → Fin 2 → ℕ}
    {st : Fin n → ℕ} {mem mem' : ℕ → Word w} (h : PermInv d K V b st mem)
    (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ (p : Fin (2 * n)) c, 0 < c → c < 7 → mem' (cl d p c) = mem (cl d (σ p) c)) :
    PermInv d K V b st mem' := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨σ.trans τ, fun p i t he => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ (σ p) i t he
  rw [hσ p 1 (by norm_num) (by norm_num), hσ p 2 (by norm_num) (by norm_num),
    hσ p 3 (by norm_num) (by norm_num), hσ p 4 (by norm_num) (by norm_num),
    hσ p 5 (by norm_num) (by norm_num), hσ p 6 (by norm_num) (by norm_num)]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem permInv_of_lev {n : ℕ} {d : ℕ} {K V : Fin n → Word w} {b : Fin n → Fin 2 → ℕ}
    {st : Fin n → ℕ} {mem : ℕ → Word w} (h : LevInv d K V b st mem) :
    PermInv d K V b st mem := ⟨Equiv.refl _, fun p i t he => by
  simp only [Equiv.refl_apply] at he; rw [he]; exact h i t⟩

noncomputable def rk1C (d N B : ℕ) : Circuit (Word w) :=
  wpass d 0 N (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 2 then l.getD 1 gz else wN w B)

def rkL (p : ℕ) (l : List (Word w)) : ℕ :=
  (if 1 ≤ p ∧ l.getD 1 gz = l.getD 2 gz then 1 else 0) +
    (if 2 ≤ p ∧ l.getD 0 gz = l.getD 2 gz then 1 else 0)

noncomputable def rk3C (d N : ℕ) : Circuit (Word w) :=
  wpass d 7 N (fun p => [cl d (p - 2) 0, cl d (p - 1) 0, cl d p 0]) (fun p _ l => wN w (rkL p l))

noncomputable def rkC (d n B : ℕ) : Circuit (Word w) :=
  rk1C d (2 * n) B ++ sortR d (2 * n) ++ rk3C d (2 * n)

theorem det_rkC (d n B : ℕ) : (rkC (w := w) d n B).Deterministic := by
  unfold rkC rk1C rk3C
  repeat' first | apply det_append | apply det_wpass | apply det_sortR

theorem arity_rkC (d n B : ℕ) : (rkC (w := w) d n B).MaxArity 8 := by
  unfold rkC rk1C rk3C
  repeat' first | apply arity_append | apply arity_sortR
  all_goals apply arity_wpass; intro p; simp

theorem cost_rkC (d n B : ℕ) : (rkC (w := w) d n B).cost ≤
    10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 16 * (2 * n) := by
  unfold rkC rk1C rk3C
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 2 then l.getD 1 gz else wN w B) (fun p => by simp)
  have h2 := cost_wpass (w := w) d 7 (2 * n) (fun p => [cl d (p - 2) 0, cl d (p - 1) 0, cl d p 0])
    (fun p _ l => wN w (rkL p l)) (fun p => by simp)
  have h5 := cost_sortR (w := w) d (2 * n)
  linarith

/-- Holder: endpoint `t` of `i` holds `i`. -/
def IsHold {n : ℕ} (st : Fin n → ℕ) (i : Fin n) (t : Fin 2) : Prop := st i = 2 + t

theorem rk_spec {n : ℕ} (d B : ℕ) (hw : 2 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (hI : CkPeel.Inv b st)
    (mem : ℕ → Word w) (h : PermInv d K V b st mem) :
    ∃ τ : Equiv.Perm (Fin (2 * n)),
      (∀ (p : Fin (2 * n)) (i : Fin n) (t : Fin 2), (τ p : ℕ) = 2 * i + t →
        runD (rkC d n B) mem (cl d p 1) = wN w t ∧ runD (rkC d n B) mem (cl d p 2) = K i ∧
        runD (rkC d n B) mem (cl d p 3) = V i ∧ runD (rkC d n B) mem (cl d p 4) = wN w i ∧
        runD (rkC d n B) mem (cl d p 5) = wN w (b i t) ∧
        runD (rkC d n B) mem (cl d p 6) = wN w (code (st i) t)) ∧
      (∀ (p : Fin (2 * n)) (i : Fin n) (t : Fin 2), (τ p : ℕ) = 2 * i + t → IsHold st i t →
        (runD (rkC d n B) mem (cl d p 7)).val < 3 ∧
        ∀ (p' : Fin (2 * n)) (i' : Fin n) (t' : Fin 2), (τ p' : ℕ) = 2 * i' + t' →
          IsHold st i' t' → b i' t' = b i t →
          runD (rkC d n B) mem (cl d p' 7) = runD (rkC d n B) mem (cl d p 7) → p' = p) ∧
      (∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (rkC d n B) mem a = mem a) := by
  classical
  set N := 2 * n with hN
  have hsm : ∀ m, m ≤ 2 * n + 3 → (wN w m).val = m := fun m hm => wN_val (by omega)
  obtain ⟨τ0, hτ0⟩ := h
  set m1 := runD (rk1C (w := w) d N B) mem with hm1
  set m2 := runD (sortR (w := w) d N) m1 with hm2
  set m3 := runD (rk3C (w := w) d N) m2 with hm3
  have hrun : runD (rkC d n B) mem = m3 := by unfold rkC; simp only [runD_append]; rfl
  rw [hrun]
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 2 then l.getD 1 gz else wN w B) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← rk1C, ← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'; exact f1 _ (fun p' _ => by unfold cl; omega)
  -- key of the record at position p (record (i,t) = τ0 p)
  have hk1 : ∀ (p : Fin N) (i : Fin n) (t : Fin 2), (τ0 p : ℕ) = 2 * i + t →
      (m1 (cl d p 0)).val = if IsHold st i t then b i t else B := by
    intro p i t he
    obtain ⟨-, -, -, -, h5, h6⟩ := hτ0 p i t he
    rw [a1 _ p.2, h6, h5]
    have hc3 := code_lt (st i) t (hst i)
    have ht := t.2
    have hiff : code (st i) t = 2 ↔ IsHold st i t := by
      unfold code IsHold; have := hst i; split_ifs <;> omega
    by_cases q : IsHold st i t
    · rw [if_pos ((wN_inj (by omega) (by omega)).2 (hiff.2 q)), if_pos q,
        wN_val (lt_trans (hb i t) hB)]
    · rw [if_neg (fun e => q (hiff.1 ((wN_inj (by omega) (by omega)).1 e))), if_neg q, wN_val hB]
  obtain ⟨σ, s1rec, s1mono, s1fr⟩ := sortR_spec d N m1
  rw [← hm2] at s1rec s1mono s1fr
  set y : ℕ → ℕ := fun q => (m2 (cl d q 0)).val with hy
  have hym : Mono N y := by
    intro a c hac hc; have := s1mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m2 (cl d a 0)).val ≤ (m2 (cl d c 0)).val
    simpa [recR, cl] using this
  have m2w : ∀ (q : Fin N) c, c < 16 → m2 (cl d q c) = m1 (cl d (σ q) c) :=
    fun q c hc => sortR_word s1rec q c hc
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 7 N (fun p => [cl d (p - 2) 0, cl d (p - 1) 0, cl d p 0])
    (fun p _ l => wN w (rkL p l)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m2
  rw [← rk3C, ← hm3] at a3 f3
  simp only [List.map_cons, List.map_nil] at a3
  have m3o : ∀ p c, c < 16 → c ≠ 7 → m3 (cl d p c) = m2 (cl d p c) := by
    intro p c hc hc'; exact f3 _ (fun p' _ => by unfold cl; omega)
  have hrk : ∀ q < N, (m3 (cl d q 7)).val = rk y q := by
    intro q hq
    rw [a3 q hq, wN_val (by unfold rkL; split_ifs <;> omega)]
    unfold rkL rk
    simp only [List.getD_cons_zero, List.getD_cons_succ, hy]
    congr 1
    · by_cases c : 1 ≤ q
      · simp only [c, true_and]; exact if_congr ⟨fun e => by rw [e], fun e => Fin.ext e⟩ rfl rfl
      · simp [c]
    · by_cases c : 2 ≤ q
      · simp only [c, true_and]; exact if_congr ⟨fun e => by rw [e], fun e => Fin.ext e⟩ rfl rfl
      · simp [c]
  -- group of a holder's bin has at most 3 elements
  have hgrp : ∀ v, v < B → (grp N y v).card ≤ 3 := by
    intro v hv
    have hx : ∀ j : Fin N, y j = (m1 (cl d (σ j) 0)).val := fun j => by
      show (m2 (cl d j 0)).val = _; rw [m2w j 0 (by norm_num)]
    rw [grp_perm σ (x := fun p => (m1 (cl d p 0)).val) hx v]
    have hle : (grp N (fun p => (m1 (cl d p 0)).val) v).card ≤ hold b st v := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · have : grp N (fun p => (m1 (cl d p 0)).val) v = ∅ := by
          unfold grp; ext r; simp; omega
        rw [this]; simp
      have hsplit : ∀ q : Fin N, (q : ℕ) = 2 * (q / 2 : ℕ) + (q % 2 : ℕ) := fun q => by omega
      unfold grp hold
      apply Finset.card_le_card_of_injOn (fun r => if h : r < N then
        (⟨(τ0 ⟨r, h⟩ : ℕ) / 2, by have := (τ0 ⟨r, h⟩).2; omega⟩ : Fin n) else ⟨0, hn⟩)
      · intro r hr
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hr.1]
        obtain ⟨hr1, hr2⟩ := hr
        have := hk1 ⟨r, hr1⟩ ⟨(τ0 ⟨r, hr1⟩ : ℕ) / 2, by have := (τ0 ⟨r, hr1⟩).2; omega⟩
          ⟨(τ0 ⟨r, hr1⟩ : ℕ) % 2, by omega⟩ (hsplit _)
        replace this := hr2.symm.trans this
        split_ifs at this with hh
        · unfold held; unfold IsHold at hh
          simp only at hh this
          have h2 : (τ0 ⟨r, hr1⟩ : ℕ) % 2 = 0 ∨ (τ0 ⟨r, hr1⟩ : ℕ) % 2 = 1 := by omega
          rcases h2 with h2 | h2
          · left
            refine ⟨by rw [hh, h2], ?_⟩
            exact (congrArg (b _) (Fin.ext (by simp [h2]))).trans this.symm
          · right
            refine ⟨by rw [hh, h2], ?_⟩
            exact (congrArg (b _) (Fin.ext (by simp [h2]))).trans this.symm
        · omega
      · intro r hr r' hr' he
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr hr'
        simp only [dif_pos hr.1, dif_pos hr'.1, Fin.mk.injEq] at he
        obtain ⟨hr1, hr2⟩ := hr
        obtain ⟨hr1', hr2'⟩ := hr'
        have k1 := hk1 ⟨r, hr1⟩ ⟨(τ0 ⟨r, hr1⟩ : ℕ) / 2, by have := (τ0 ⟨r, hr1⟩).2; omega⟩
          ⟨(τ0 ⟨r, hr1⟩ : ℕ) % 2, by omega⟩ (hsplit _)
        have k2 := hk1 ⟨r', hr1'⟩ ⟨(τ0 ⟨r', hr1'⟩ : ℕ) / 2, by have := (τ0 ⟨r', hr1'⟩).2; omega⟩
          ⟨(τ0 ⟨r', hr1'⟩ : ℕ) % 2, by omega⟩ (hsplit _)
        replace k1 := hr2.symm.trans k1
        replace k2 := hr2'.symm.trans k2
        split_ifs at k1 k2 with q1 q2 <;> try omega
        unfold IsHold at q1 q2
        simp only at q1 q2
        have hfe : (⟨(τ0 ⟨r, hr1⟩ : ℕ) / 2, by have := (τ0 ⟨r, hr1⟩).2; omega⟩ : Fin n) =
            ⟨(τ0 ⟨r', hr1'⟩ : ℕ) / 2, by have := (τ0 ⟨r', hr1'⟩).2; omega⟩ := Fin.ext he
        have q1' := (congrArg st hfe).symm.trans q1
        have : (τ0 ⟨r, hr1⟩ : ℕ) = τ0 ⟨r', hr1'⟩ := by omega
        simpa using congrArg Fin.val (τ0.injective (Fin.ext this))
    exact hle.trans (hI v).1
  refine ⟨σ.trans τ0, fun p i t he => ?_, fun p i t he hh => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ0 (σ p) i t he
    simp only [m3o _ _ (by norm_num : 1 < 16) (by norm_num), m3o _ _ (by norm_num : 2 < 16) (by norm_num),
      m3o _ _ (by norm_num : 3 < 16) (by norm_num), m3o _ _ (by norm_num : 4 < 16) (by norm_num),
      m3o _ _ (by norm_num : 5 < 16) (by norm_num), m3o _ _ (by norm_num : 6 < 16) (by norm_num),
      m2w p _ (by norm_num : 1 < 16), m2w p _ (by norm_num : 2 < 16), m2w p _ (by norm_num : 3 < 16),
      m2w p _ (by norm_num : 4 < 16), m2w p _ (by norm_num : 5 < 16), m2w p _ (by norm_num : 6 < 16),
      m1o _ _ (by norm_num : 0 < 1) (by norm_num), m1o _ _ (by norm_num : 0 < 2) (by norm_num),
      m1o _ _ (by norm_num : 0 < 3) (by norm_num), m1o _ _ (by norm_num : 0 < 4) (by norm_num),
      m1o _ _ (by norm_num : 0 < 5) (by norm_num), m1o _ _ (by norm_num : 0 < 6) (by norm_num)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hyp : y p = b i t := by
      show (m2 (cl d p 0)).val = _
      rw [m2w p 0 (by norm_num), hk1 (σ p) i t he, if_pos hh]
    have hg := hgrp (b i t) (hb i t)
    rw [← hyp] at hg
    obtain ⟨hlt, huniq⟩ := CkWin.rk_spec hym p.2 hg
    refine ⟨by rw [hrk p p.2]; exact hlt, fun p' i' t' he' hh' hbb hr => ?_⟩
    have hyp' : y p' = b i' t' := by
      show (m2 (cl d p' 0)).val = _
      rw [m2w p' 0 (by norm_num), hk1 (σ p') i' t' he', if_pos hh']
    have := huniq p' p'.2 (by rw [hyp', hyp, hbb]) (by
      rw [← hrk p' p'.2, ← hrk p p.2, hr])
    exact Fin.ext this
  · rw [f3 a (fun p _ => by unfold cl; omega), s1fr a ha, f1 a (fun p _ => by unfold cl; omega)]

end OblivRAMLib.CkRank

end


-- ===== Solutions.OblivRAMLib.CkRoute2 =====
section

/-! # OblivRAMLib.CkRoute2 — routing relative to a base array (records permuted between routings) -/

set_option autoImplicit false

namespace OblivRAMLib.CkRoute2

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkRoute

variable {w : ℕ}

/-- Words `1..7` of the records of `mem` are those of `m0`, permuted. -/
def PermB (d N1 : ℕ) (m0 mem : ℕ → Word w) : Prop :=
  ∃ τ : Equiv.Perm (Fin N1), ∀ (p : Fin N1) c, 0 < c → c < 8 → mem (cl d p c) = m0 (cl d (τ p) c)

theorem permB_refl (d N1 : ℕ) (m0 : ℕ → Word w) : PermB d N1 m0 m0 :=
  ⟨Equiv.refl _, fun _ _ _ _ => rfl⟩

theorem route_perm (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ)
    (hw : 2 * P + 2 ≤ 2 ^ w) (hPN : P ≤ N1)
    (hout1 : ∀ b c b' c', b < P → c < 4 → b' < P → c' < 4 → outT b + c = outT b' + c' →
      b = b' ∧ c = c')
    (hout2 : ∀ b c, b < P → c < 4 → outT b + c < d)
    (m0 mem : ℕ → Word w) (hP : PermB d N1 m0 mem) (x : ℕ → ℕ)
    (hx : ∀ p < N1, x p = (κ [m0 (cl d p 6), m0 (cl d p 7), m0 (cl d p 5), m0 (cl d p 4)]).val)
    (hA : ∀ i < P, Ex N1 (· = 2 * i + 1) x ∧ AtMost N1 (· = 2 * i + 1) x)
    (hB : ∀ i < P, AtMost N1 (· = 2 * i) x)
    (hC : ∀ p < N1, x p ≤ 2 * P) :
    PermB d N1 m0 (runD (routeC d N1 P κ outT) mem) ∧
      (∀ b < P, (runD (routeC d N1 P κ outT) mem (outT b) = wN w 1 ↔ ∃ p < N1, x p = 2 * b) ∧
        (runD (routeC d N1 P κ outT) mem (outT b) = wN w 1 ∨
          runD (routeC d N1 P κ outT) mem (outT b) = gz)) ∧
      (∀ b < P, ∀ p < N1, x p = 2 * b → ∀ c, 1 ≤ c → c < 4 →
        runD (routeC d N1 P κ outT) mem (outT b + c) = m0 (cl d p (c + 1))) ∧
      (∀ a, (a < d ∨ d + 16 * N1 ≤ a) → (∀ b < P, ∀ c < 4, outT b + c ≠ a) →
        runD (routeC d N1 P κ outT) mem a = mem a) := by
  obtain ⟨τ, hτ⟩ := hP
  set x' : ℕ → ℕ := fun p => if h : p < N1 then x (τ ⟨p, h⟩) else 0 with hx'
  have hperm : PermOn N1 x x' := ⟨τ, fun r => by simp [hx']⟩
  have hx'v : ∀ p < N1, x' p = (κ [mem (cl d p 6), mem (cl d p 7), mem (cl d p 5),
      mem (cl d p 4)]).val := by
    intro p hp
    simp only [hx', dif_pos hp]
    rw [hx _ (τ ⟨p, hp⟩).2]
    have e := fun c (h1 : 0 < c) (h2 : c < 8) => hτ ⟨p, hp⟩ c h1 h2
    rw [e 6 (by norm_num) (by norm_num), e 7 (by norm_num) (by norm_num),
      e 5 (by norm_num) (by norm_num), e 4 (by norm_num) (by norm_num)]
  obtain ⟨⟨τ', hτ'⟩, h2, h3, h4⟩ := route_spec d N1 P κ outT hw hPN hout1 hout2 mem x' hx'v
    (fun i hi => ⟨(hperm.ex_iff _).1 (hA i hi).1, hperm.atMost (hA i hi).2⟩)
    (fun i hi => hperm.atMost (hB i hi))
    (hperm.all (P := fun v => v ≤ 2 * P) hC)
  refine ⟨⟨τ'.trans τ, fun p c hc hc' => by rw [hτ' p c hc hc', hτ _ c hc hc']; rfl⟩,
    fun b hb => ⟨?_, (h2 b hb).2⟩, fun b hb p hp hxp c hc hc' => ?_, h4⟩
  · rw [(h2 b hb).1]
    exact (hperm.ex_iff (· = 2 * b)).symm
  · set q := τ.symm ⟨p, hp⟩
    have hq : x' q = 2 * b := by simp [hx', q, hxp]
    rw [h3 b hb q q.2 hq c hc hc', hτ q (c + 1) (by omega) (by omega)]
    simp [q]

end OblivRAMLib.CkRoute2

end


-- ===== Solutions.OblivRAMLib.CkPlace =====
section

/-! # OblivRAMLib.CkPlace — placement: stash, ranks, placeholders, six routings

Table: `2P` bins of `3` slots (slot `z = 3v + r` at `T0 + 4z`), `3` scratch slots, then `sp`
stash slots. `place_spec`: after the peeling rounds (every bin holds `≤ 3` elements, at most
`sp` elements still active), the table holds every element exactly once, in a slot of one of its
two bins or in the stash (`TabRep`). -/

set_option autoImplicit false

namespace OblivRAMLib.CkPlace

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkRoute OblivRAMLib.CkRoute2 OblivRAMLib.CkRank
open OblivRAMLib.CkStash OblivRAMLib.CkPeel

variable {w : ℕ}

noncomputable def phC (d n P : ℕ) : Circuit (Word w) :=
  wpass (d + 16 * (2 * n)) 6 P (fun _ => []) (fun _ _ _ => wN w 5) ++
  wpass (d + 16 * (2 * n)) 4 P (fun _ => []) (fun b _ _ => wN w b)

def kap (P h r : ℕ) (l : List (Word w)) : Word w :=
  if l.getD 0 gz = wN w 2 ∧ l.getD 1 gz = wN w r ∧ h * P ≤ (l.getD 2 gz).val ∧
      (l.getD 2 gz).val < h * P + P
  then wN w (2 * ((l.getD 2 gz).val - h * P))
  else if l.getD 0 gz = wN w 5 then wN w (2 * (l.getD 3 gz).val + 1) else wN w (2 * P)

def outT (T0 P h r b : ℕ) : ℕ := T0 + 4 * (3 * (h * P + b) + r)

noncomputable def rtC (d n P T0 h r : ℕ) : Circuit (Word w) :=
  routeC d (2 * n + P) P (kap P h r) (outT T0 P h r)

noncomputable def placeC (d n P sp T0 : ℕ) : Circuit (Word w) :=
  stC d n sp (T0 + 4 * (6 * P + 3)) ++ rkC d n (2 * P) ++ phC d n P ++
  rtC d n P T0 0 0 ++ rtC d n P T0 0 1 ++ rtC d n P T0 0 2 ++
  rtC d n P T0 1 0 ++ rtC d n P T0 1 1 ++ rtC d n P T0 1 2

theorem det_placeC (d n P sp T0 : ℕ) : (placeC (w := w) d n P sp T0).Deterministic := by
  have hr := fun h r => det_routeC (w := w) d (2 * n + P) P (kap P h r) (outT T0 P h r)
  exact det_append (det_append (det_append (det_append (det_append (det_append (det_append
    (det_append (det_stC d n sp _) (det_rkC d n _)) (det_append (det_wpass _ _ _ _ _)
    (det_wpass _ _ _ _ _))) (hr 0 0)) (hr 0 1)) (hr 0 2)) (hr 1 0)) (hr 1 1)) (hr 1 2)

theorem arity_placeC (d n P sp T0 : ℕ) : (placeC (w := w) d n P sp T0).MaxArity 8 := by
  have hr := fun h r => arity_routeC (w := w) d (2 * n + P) P (kap P h r) (outT T0 P h r)
  exact arity_append (arity_append (arity_append (arity_append (arity_append (arity_append
    (arity_append (arity_append (arity_stC d n sp _) (arity_rkC d n _))
    (arity_append (arity_wpass _ _ _ _ _ (fun _ => by simp))
    (arity_wpass _ _ _ _ _ (fun _ => by simp)))) (hr 0 0)) (hr 0 1)) (hr 0 2)) (hr 1 0))
    (hr 1 1)) (hr 1 2)

theorem cost_placeC (d n P sp T0 : ℕ) : (placeC (w := w) d n P sp T0).cost ≤
    14 * (10 ^ 66 * (2 * n + P) * Nat.clog 2 (2 * n + P)) + 210 * (2 * n + P) + 8 * sp := by
  have h1 := cost_stC (w := w) d n sp (T0 + 4 * (6 * P + 3))
  have h2 := cost_rkC (w := w) d n (2 * P)
  have h3 := cost_wpass (w := w) (d + 16 * (2 * n)) 6 P (fun _ => []) (fun _ _ _ => wN w 5)
    (fun _ => by simp)
  have h4 := cost_wpass (w := w) (d + 16 * (2 * n)) 4 P (fun _ => []) (fun b _ _ => wN w b)
    (fun _ => by simp)
  have hr : ∀ h r, (rtC (w := w) d n P T0 h r).cost ≤
      2 * (10 ^ 66 * (2 * n + P) * Nat.clog 2 (2 * n + P)) + 24 * (2 * n + P) + 8 * P :=
    fun h r => cost_routeC (w := w) d (2 * n + P) P (kap P h r) (outT T0 P h r)
  have h5 := hr 0 0; have h6 := hr 0 1; have h7 := hr 0 2
  have h8 := hr 1 0; have h9 := hr 1 1; have h10 := hr 1 2
  have m1 : 10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) ≤
      10 ^ 66 * (2 * n + P) * Nat.clog 2 (2 * n + P) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.clog_mono_right _ (by omega))
  have e : (placeC (w := w) d n P sp T0).cost =
      (stC (w := w) d n sp (T0 + 4 * (6 * P + 3))).cost + (rkC (w := w) d n (2 * P)).cost +
      ((wpass (w := w) (d + 16 * (2 * n)) 6 P (fun _ => []) (fun _ _ _ => wN w 5)).cost +
       (wpass (w := w) (d + 16 * (2 * n)) 4 P (fun _ => []) (fun b _ _ => wN w b)).cost) +
      (rtC (w := w) d n P T0 0 0).cost + (rtC (w := w) d n P T0 0 1).cost +
      (rtC (w := w) d n P T0 0 2).cost + (rtC (w := w) d n P T0 1 0).cost +
      (rtC (w := w) d n P T0 1 1).cost + (rtC (w := w) d n P T0 1 2).cost := by
    simp only [placeC, phC, cost_append]
  rw [e]
  omega

/-- The table invariant: every live element of `X` is in exactly one flagged slot, of one of its
two bins (`z < 3B`) or of the stash (`3B + 3 ≤ z`); flagged slots hold live elements. -/
def TabRep {n : ℕ} (T0 B sp : ℕ) (X : Fin n → OblivHT.Elem w) (b : Fin n → Fin 2 → ℕ)
    (m : ℕ → Word w) : Prop :=
  (∀ z, z < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 →
    ∃ h : (m (T0 + 4 * z + 3)).val < n,
      X ⟨_, h⟩ = some (m (T0 + 4 * z + 1), m (T0 + 4 * z + 2)) ∧
      ((z < 3 * B ∧ (z / 3 = b ⟨_, h⟩ 0 ∨ z / 3 = b ⟨_, h⟩ 1)) ∨ 3 * B + 3 ≤ z)) ∧
  (∀ z z', z < 3 * B + 3 + sp → z' < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 →
    m (T0 + 4 * z') = wN w 1 → m (T0 + 4 * z + 3) = m (T0 + 4 * z' + 3) → z = z') ∧
  (∀ i : Fin n, X i ≠ none → ∃ z, z < 3 * B + 3 + sp ∧ m (T0 + 4 * z) = wN w 1 ∧
    (m (T0 + 4 * z + 3)).val = i)

theorem outT_inj (T0 P h r : ℕ) (hh : h < 2) (b c b' c' : ℕ) (hc : c < 4) (hc' : c' < 4)
    (he : outT T0 P h r b + c = outT T0 P h r b' + c') : b = b' ∧ c = c' := by
  unfold outT at he
  interval_cases h <;> omega

theorem outT_lt (T0 P h r : ℕ) (hh : h < 2) (hr : r < 3) (b c : ℕ) (hb : b < P) (hc : c < 4) :
    outT T0 P h r b + c < T0 + 4 * (6 * P) := by
  unfold outT; interval_cases h <;> omega

theorem outT_ne (T0 P h r h' r' : ℕ) (hh : h < 2) (hr : r < 3) (hh' : h' < 2) (hr' : r' < 3)
    (b c b' c' : ℕ) (hb : b < P) (hc : c < 4) (hb' : b' < P) (hc' : c' < 4)
    (he : outT T0 P h r b + c = outT T0 P h' r' b' + c') : h = h' ∧ r = r' := by
  unfold outT at he
  interval_cases h <;> interval_cases h' <;> omega

/-- The slot `z = 3v + r` of bin `v < 2P` is `outT` of half `v / P`. -/
theorem outT_slot (T0 P v r : ℕ) (hP : 0 < P) (hv : v < 2 * P) :
    outT T0 P (v / P) r (v % P) = T0 + 4 * (3 * v + r) := by
  unfold outT
  have := Nat.div_add_mod v P
  rw [mul_comm (v / P) P] at *; omega

end OblivRAMLib.CkPlace

end


-- ===== Solutions.OblivRAMLib.CkPlace2 =====
section

/-! # OblivRAMLib.CkPlace2 — the six routings as a list, and their joint spec -/

set_option autoImplicit false

namespace OblivRAMLib.CkPlace

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkRoute OblivRAMLib.CkRoute2 OblivRAMLib.CkRank
open OblivRAMLib.CkStash OblivRAMLib.CkPeel

variable {w : ℕ}

noncomputable def rtsC (d n P T0 : ℕ) : List (ℕ × ℕ) → Circuit (Word w)
  | [] => []
  | x :: L => rtC d n P T0 x.1 x.2 ++ rtsC d n P T0 L

def L6 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

theorem run_placeC (d n P sp T0 : ℕ) (mem : ℕ → Word w) :
    runD (placeC (w := w) d n P sp T0) mem = runD (rtsC d n P T0 L6) (runD (phC d n P)
      (runD (rkC d n (2 * P)) (runD (stC d n sp (T0 + 4 * (6 * P + 3))) mem))) := by
  simp only [placeC, rtsC, L6, runD_append, runD_nil]

/-- The routing key of record `p` for routing `(h, r)`, read from the base memory `mP`. -/
def xf (d P : ℕ) (mP : ℕ → Word w) (h r p : ℕ) : ℕ :=
  (kap P h r [mP (cl d p 6), mP (cl d p 7), mP (cl d p 5), mP (cl d p 4)]).val

def SlotOK (d N1 P T0 h r b : ℕ) (mP m : ℕ → Word w) : Prop :=
  (m (outT T0 P h r b) = wN w 1 ↔ ∃ p < N1, xf d P mP h r p = 2 * b) ∧
  (m (outT T0 P h r b) = wN w 1 ∨ m (outT T0 P h r b) = gz) ∧
  (∀ p < N1, xf d P mP h r p = 2 * b → ∀ c, 1 ≤ c → c < 4 →
    m (outT T0 P h r b + c) = mP (cl d p (c + 1)))

theorem rts_spec (d n P T0 : ℕ) (hw : 2 * P + 2 ≤ 2 ^ w) (hT : T0 + 4 * (6 * P) ≤ d)
    (mP : ℕ → Word w)
    (hx : ∀ h r, h < 2 → r < 3 →
      (∀ i < P, Ex (2 * n + P) (· = 2 * i + 1) (xf d P mP h r) ∧
        AtMost (2 * n + P) (· = 2 * i + 1) (xf d P mP h r)) ∧
      (∀ i < P, AtMost (2 * n + P) (· = 2 * i) (xf d P mP h r)) ∧
      (∀ p < 2 * n + P, xf d P mP h r p ≤ 2 * P)) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1 < 2 ∧ x.2 < 3) → L.Nodup → ∀ m : ℕ → Word w,
      PermB d (2 * n + P) mP m →
      PermB d (2 * n + P) mP (runD (rtsC d n P T0 L) m) ∧
      (∀ x ∈ L, ∀ b < P, SlotOK d (2 * n + P) P T0 x.1 x.2 b mP (runD (rtsC d n P T0 L) m)) ∧
      (∀ a, (a < d ∨ d + 16 * (2 * n + P) ≤ a) →
        (∀ x ∈ L, ∀ b < P, ∀ c < 4, outT T0 P x.1 x.2 b + c ≠ a) →
        runD (rtsC d n P T0 L) m a = m a)
  | [], _, _, m, hm => ⟨hm, by simp, fun _ _ _ => rfl⟩
  | x :: L, hL, hnd, m, hm => by
    have hx1 := hL x (by simp)
    obtain ⟨hA, hB, hC⟩ := hx x.1 x.2 hx1.1 hx1.2
    obtain ⟨p1, p2, p3, p4⟩ := route_perm (w := w) d (2 * n + P) P (kap P x.1 x.2)
      (outT T0 P x.1 x.2) hw (by omega)
      (fun b c b' c' _ hc _ hc' he => outT_inj T0 P x.1 x.2 hx1.1 b c b' c' hc hc' he)
      (fun b c hb hc => by have := outT_lt T0 P x.1 x.2 hx1.1 hx1.2 b c hb hc; omega)
      mP m hm (xf d P mP x.1 x.2) (fun p _ => rfl) hA hB hC
    have hrun : runD (rtsC d n P T0 (x :: L)) m =
        runD (rtsC d n P T0 L) (runD (routeC d (2 * n + P) P (kap P x.1 x.2)
          (outT T0 P x.1 x.2)) m) := by
      simp only [rtsC, runD_append, rtC]
    rw [hrun]
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨q1, q2, q3⟩ := rts_spec d n P T0 hw hT mP hx L (fun y hy => hL y (by simp [hy]))
      hnd'.2 _ p1
    have hkeep : ∀ b < P, ∀ c < 4, runD (rtsC d n P T0 L) (runD (routeC d (2 * n + P) P
        (kap P x.1 x.2) (outT T0 P x.1 x.2)) m) (outT T0 P x.1 x.2 b + c) =
        runD (routeC d (2 * n + P) P (kap P x.1 x.2) (outT T0 P x.1 x.2)) m
          (outT T0 P x.1 x.2 b + c) := by
      intro b hb c hc
      apply q3
      · left; have := outT_lt T0 P x.1 x.2 hx1.1 hx1.2 b c hb hc; omega
      · intro y hy b' hb' c' hc' he
        have hy1 := hL y (by simp [hy])
        obtain ⟨e1, e2⟩ := outT_ne T0 P y.1 y.2 x.1 x.2 hy1.1 hy1.2 hx1.1 hx1.2 b' c' b c hb' hc'
          hb hc he
        exact hnd'.1 (by rw [show x = y from Prod.ext e1.symm e2.symm]; exact hy)
    refine ⟨q1, ?_, ?_⟩
    · intro y hy b hb
      rcases List.mem_cons.mp hy with rfl | hy
      · have k0 := hkeep b hb 0 (by norm_num)
        simp only [add_zero] at k0
        obtain ⟨f1, f2⟩ := p2 b hb
        refine ⟨by rw [k0]; exact f1, by rw [k0]; exact f2, fun p hp hxp c hc1 hc4 => ?_⟩
        rw [hkeep b hb c (by omega)]
        exact p3 b hb p hp hxp c hc1 hc4
      · exact q2 y hy b hb
    · intro a ha hne
      rw [q3 a ha (fun y hy => hne y (by simp [hy]))]
      exact p4 a ha (hne x (by simp))

theorem kap_real (P h r e t v : ℕ) (y z : Word w) (hw : 2 * P + 8 ≤ 2 ^ w) (he : e ≤ 3)
    (hv : v < 2 * P) :
    (kap P h r [wN w (code e t), y, wN w v, z]).val =
      if e = 2 + t ∧ y = wN w r ∧ h * P ≤ v ∧ v < h * P + P then 2 * (v - h * P) else 2 * P := by
  have hs : ∀ m, m ≤ 2 * P + 7 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hc := code_lt e t he
  have c2 : wN w (code e t) = wN w 2 ↔ e = 2 + t := by
    rw [wN_inj (by omega) (by omega)]; unfold code; split_ifs <;> omega
  have c5 : ¬ wN w (code e t) = wN w 5 := by rw [wN_inj (by omega) (by omega)]; omega
  unfold kap
  simp only [List.getD_cons_zero, List.getD_cons_succ, hs v (by omega), c2, c5, ↓reduceIte]
  split_ifs <;> exact hs _ (by omega)

theorem kap_ph (P h r b' : ℕ) (y z : Word w) (hw : 2 * P + 8 ≤ 2 ^ w) (hb : b' < P) :
    (kap P h r [wN w 5, y, z, wN w b']).val = 2 * b' + 1 := by
  have hs : ∀ m, m ≤ 2 * P + 7 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have c5 : ¬ (wN w 5 : Word w) = wN w 2 := by rw [wN_inj (by omega) (by omega)]; omega
  unfold kap
  simp only [List.getD_cons_zero, List.getD_cons_succ, c5, false_and, ↓reduceIte, hs b' (by omega)]
  exact hs _ (by omega)

theorem r1_of {n : ℕ} (X : Fin n → OblivHT.Elem w) (m : ℕ → Word w) (a : ℕ) (i : Fin n)
    (K V : Word w) (hn : n < 2 ^ w) (h3 : m (a + 3) = wN w i) (h1 : m (a + 1) = K)
    (h2 : m (a + 2) = V) (hX : X i = some (K, V)) (Q : Fin n → Prop) (hQ : Q i) :
    ∃ h : (m (a + 3)).val < n, X ⟨_, h⟩ = some (m (a + 1), m (a + 2)) ∧ Q ⟨_, h⟩ := by
  have hv : (m (a + 3)).val = i := by rw [h3]; exact wN_val (by omega)
  refine ⟨hv ▸ i.2, ?_⟩
  have : (⟨(m (a + 3)).val, hv ▸ i.2⟩ : Fin n) = i := Fin.ext hv
  rw [this, h1, h2]; exact ⟨hX, hQ⟩

end OblivRAMLib.CkPlace

end


-- ===== Solutions.OblivRAMLib.CkPlace3 =====
section

/-! # OblivRAMLib.CkPlace3 — `place_spec`: the placement circuit establishes `TabRep` -/

set_option autoImplicit false

namespace OblivRAMLib.CkPlace

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkRoute OblivRAMLib.CkRoute2 OblivRAMLib.CkRank
open OblivRAMLib.CkStash OblivRAMLib.CkPeel

variable {w : ℕ}

theorem place_spec {n : ℕ} (d P sp T0 : ℕ) (hw1 : 2 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w) (hP : 0 < P)
    (hsp : sp ≤ 2 * n) (hd : T0 + 4 * (6 * P + 3) + 4 * sp ≤ d)
    (X : Fin n → OblivHT.Elem w) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ)
    (hb : ∀ i t, b i t < 2 * P) (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (hI : Inv b st)
    (hact : nAct st ≤ sp)
    (hX0 : ∀ i, st i = 0 → X i = none) (hX1 : ∀ i, st i ≠ 0 → X i = some (K i, V i))
    (mem : ℕ → Word w) (hL : LevInv d K V b st mem)
    (hscr : ∀ z < 3, mem (T0 + 4 * (6 * P + z)) ≠ wN w 1) :
    TabRep T0 (2 * P) sp X b (runD (placeC d n P sp T0) mem) ∧
    ∀ a, (a < T0 ∨ d + 16 * (2 * n + P) ≤ a) → runD (placeC d n P sp T0) mem a = mem a := by
  classical
  have hsm : ∀ m, m + 8 ≤ 2 ^ w → (wN w m).val = m := fun m hm => wN_val (by omega)
  set S0 := T0 + 4 * (6 * P + 3) with hS0
  have hrun := run_placeC (w := w) d n P sp T0 mem
  rw [hrun]
  -- stash
  obtain ⟨⟨τs, hτs⟩, s2, s3, s4, s5, s6⟩ :=
    st_spec (w := w) d sp S0 (by omega) hsp (by omega) K V b st hst mem hL
  set mS := runD (stC (w := w) d n sp S0) mem with hmS
  have hPI : PermInv d K V b st mS :=
    permInv_of_perm (permInv_of_lev hL) τs (fun p c h0 h7 => hτs p c h0 (by omega))
  -- ranks
  obtain ⟨τ, r1, r2, r3⟩ :=
    rk_spec (w := w) d (2 * P) (by omega) (by omega) K V b hb st hst hI mS hPI
  set mR := runD (rkC (w := w) d n (2 * P)) mS with hmR
  -- placeholders
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) (d + 16 * (2 * n)) 6 P (fun _ => [])
    (fun _ _ _ => wN w 5) (by norm_num) (by simp) mR
  obtain ⟨a2, f2⟩ := wpass_spec (w := w) (d + 16 * (2 * n)) 4 P (fun _ => [])
    (fun b _ _ => wN w b) (by norm_num) (by simp)
    (runD (wpass (d + 16 * (2 * n)) 6 P (fun _ => []) (fun _ _ _ => wN w 5)) mR)
  set mP := runD (phC (w := w) d n P) mR with hmP
  have hmP' : mP = runD (wpass (d + 16 * (2 * n)) 4 P (fun _ => []) (fun b _ _ => wN w b))
      (runD (wpass (d + 16 * (2 * n)) 6 P (fun _ => []) (fun _ _ _ => wN w 5)) mR) := by
    simp only [hmP, phC, runD_append]
  have hphF : ∀ a, (a < d + 16 * (2 * n) ∨ d + 16 * (2 * n + P) ≤ a) → mP a = mR a := by
    intro a ha
    rw [hmP', f2 a (fun p hp => by unfold cl; omega), f1 a (fun p hp => by unfold cl; omega)]
  have hphR : ∀ p, p < 2 * n → ∀ c, c < 16 → mP (cl d p c) = mR (cl d p c) :=
    fun p hp c hc => hphF _ (Or.inl (by unfold cl; omega))
  have hph6 : ∀ b', b' < P → mP (cl d (2 * n + b') 6) = wN w 5 := by
    intro b' hb'
    have e : cl d (2 * n + b') 6 = cl (d + 16 * (2 * n)) b' 6 := by unfold cl; ring
    rw [e, hmP', f2 _ (fun p hp => by unfold cl; omega), a1 b' hb']
  have hph4 : ∀ b', b' < P → mP (cl d (2 * n + b') 4) = wN w b' := by
    intro b' hb'
    have e : cl d (2 * n + b') 4 = cl (d + 16 * (2 * n)) b' 4 := by unfold cl; ring
    rw [e, hmP', a2 b' hb']
  -- the routing keys
  have hxr : ∀ (p : Fin (2 * n)) (i : Fin n) (t : Fin 2), (τ p : ℕ) = 2 * i + t → ∀ h r,
      xf d P mP h r p = if st i = 2 + t ∧ mR (cl d p 7) = wN w r ∧ h * P ≤ b i t ∧
        b i t < h * P + P then 2 * (b i t - h * P) else 2 * P := by
    intro p i t he h r
    obtain ⟨_, _, _, w4, w5, w6⟩ := r1 p i t he
    unfold xf
    rw [hphR p p.2 6 (by norm_num), hphR p p.2 7 (by norm_num), hphR p p.2 5 (by norm_num),
      hphR p p.2 4 (by norm_num), w6, w5, w4]
    exact kap_real P h r (st i) t (b i t) _ _ (by omega) (hst i) (hb i t)
  have hxp : ∀ b', b' < P → ∀ h r, xf d P mP h r (2 * n + b') = 2 * b' + 1 := by
    intro b' hb' h r
    unfold xf; rw [hph6 b' hb', hph4 b' hb']
    exact kap_ph P h r b' _ _ (by omega) hb'
  have hreal : ∀ (p : Fin (2 * n)) h r, ∃ (i : Fin n) (t : Fin 2), (τ p : ℕ) = 2 * i + t ∧
      ∃ k, xf d P mP h r p = 2 * k ∧ k ≤ P ∧
        (k < P → st i = 2 + t ∧ mR (cl d p 7) = wN w r ∧ b i t = h * P + k) := by
    intro p h r
    obtain ⟨i, t, he⟩ := pos_split (τ p).2
    refine ⟨i, t, he, ?_⟩
    rw [hxr p i t he h r]
    split_ifs with hc
    · exact ⟨_, rfl, by have := hb i t; omega, fun _ => ⟨hc.1, hc.2.1, by omega⟩⟩
    · exact ⟨P, rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  have hsplit : ∀ p, p < 2 * n + P → p < 2 * n ∨ ∃ b', b' < P ∧ p = 2 * n + b' := by
    intro p hp
    by_cases h : p < 2 * n
    · exact Or.inl h
    · exact Or.inr ⟨p - 2 * n, by omega, by omega⟩
  have hx : ∀ h r, h < 2 → r < 3 →
      (∀ i < P, Ex (2 * n + P) (· = 2 * i + 1) (xf d P mP h r) ∧
        AtMost (2 * n + P) (· = 2 * i + 1) (xf d P mP h r)) ∧
      (∀ i < P, AtMost (2 * n + P) (· = 2 * i) (xf d P mP h r)) ∧
      (∀ p < 2 * n + P, xf d P mP h r p ≤ 2 * P) := by
    intro h r _ _
    -- odd keys come only from placeholders
    have hodd : ∀ p, p < 2 * n + P → ∀ i, xf d P mP h r p = 2 * i + 1 → p = 2 * n + i := by
      intro p hp i hi
      rcases hsplit p hp with hp2 | ⟨b', hb', rfl⟩
      · obtain ⟨_, _, _, k, hk, _⟩ := hreal ⟨p, hp2⟩ h r
        simp only at hk; omega
      · rw [hxp b' hb'] at hi; omega
    refine ⟨fun i hi => ⟨⟨2 * n + i, by omega, hxp i hi h r⟩, fun p p' hp hp' e e' => ?_⟩,
      fun i hi p p' hp hp' e e' => ?_, fun p hp => ?_⟩
    · rw [hodd p hp i e, hodd p' hp' i e']
    · simp only at e e'
      rcases hsplit p hp with hp2 | ⟨b', hb', rfl⟩
      · rcases hsplit p' hp' with hp2' | ⟨b'', hb'', rfl⟩
        · obtain ⟨i0, t0, he0, k, hk, _, hk3⟩ := hreal ⟨p, hp2⟩ h r
          obtain ⟨i1, t1, he1, k', hk', _, hk3'⟩ := hreal ⟨p', hp2'⟩ h r
          simp only at hk hk'
          obtain ⟨c1, c2, c3⟩ := hk3 (by omega)
          obtain ⟨c1', c2', c3'⟩ := hk3' (by omega)
          have := (r2 ⟨p, hp2⟩ i0 t0 he0 c1).2 ⟨p', hp2'⟩ i1 t1 he1 c1' (by omega)
            (c2'.trans c2.symm)
          exact (congrArg Fin.val this).symm
        · rw [hxp b'' hb''] at e'; omega
      · rw [hxp b' hb'] at e; omega
    · rcases hsplit p hp with hp2 | ⟨b', hb', rfl⟩
      · obtain ⟨_, _, _, k, hk, hk2, _⟩ := hreal ⟨p, hp2⟩ h r
        simp only at hk; omega
      · rw [hxp b' hb']; omega
  have hL6 : ∀ x ∈ L6, x.1 < 2 ∧ x.2 < 3 := by simp [L6]
  have hnd : L6.Nodup := by simp [L6]
  obtain ⟨_, t2, t3⟩ := rts_spec (w := w) d n P T0 (by omega) (by omega) mP hx L6 hL6 hnd mP
    (permB_refl _ _ _)
  set mF := runD (rtsC (w := w) d n P T0 L6) mP with hmF
  have hL6m : ∀ h r, h < 2 → r < 3 → (h, r) ∈ L6 := by
    intro h r hh hr; interval_cases h <;> interval_cases r <;> simp [L6]
  have hfrS : ∀ a, T0 + 4 * (6 * P) ≤ a → a < d → mF a = mS a := by
    intro a ha1 ha2
    rw [t3 a (Or.inl ha2) (fun x hx b' hb' c hc => by
      have := outT_lt T0 P x.1 x.2 (hL6 x hx).1 (hL6 x hx).2 b' c hb' hc; omega),
      hphF a (Or.inl (by omega)), r3 a (Or.inl ha2)]
  have hstF : ∀ z, 6 * P + 3 ≤ z → z < 6 * P + 3 + sp →
      mF (T0 + 4 * z) = mS (S0 + 4 * (z - (6 * P + 3))) := by
    intro z h1 h2; rw [hfrS _ (by omega) (by omega)]; congr 1; omega
  have hstC : ∀ z c, 6 * P + 3 ≤ z → z < 6 * P + 3 + sp → c < 4 →
      mF (T0 + 4 * z + c) = mS (S0 + 4 * (z - (6 * P + 3)) + c) := by
    intro z c h1 h2 hc; rw [hfrS _ (by omega) (by omega)]; congr 1; omega
  have hslot : ∀ z, z < 6 * P → ∃ h r b', h < 2 ∧ r < 3 ∧ b' < P ∧ z = 3 * (h * P + b') + r := by
    intro z hz
    refine ⟨z / 3 / P, z % 3, z / 3 % P, ?_, by omega, Nat.mod_lt _ hP, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hP]; omega
    · have := Nat.div_add_mod (z / 3) P; rw [mul_comm] at this; omega
  have hcls : ∀ z, z < 6 * P + 3 + sp → mF (T0 + 4 * z) = wN w 1 → ∃ i : Fin n,
      mF (T0 + 4 * z + 1) = K i ∧ mF (T0 + 4 * z + 2) = V i ∧ mF (T0 + 4 * z + 3) = wN w i ∧
      ((∃ (p : Fin (2 * n)) (t : Fin 2), (τ p : ℕ) = 2 * i + t ∧ st i = 2 + t ∧
         z = 3 * b i t + (mR (cl d p 7)).val ∧ (mR (cl d p 7)).val < 3) ∨
        (st i = 1 ∧ 6 * P + 3 ≤ z)) := by
    intro z hz hf
    rcases lt_or_ge z (6 * P) with hzt | hzt
    · obtain ⟨h, r, b', hh, hr, hb', rfl⟩ := hslot z hzt
      have hO := t2 (h, r) (hL6m h r hh hr) b' hb'
      dsimp only [SlotOK, outT] at hO
      obtain ⟨o1, -, o3⟩ := hO
      obtain ⟨p, hp, hx2⟩ := o1.1 hf
      rcases hsplit p hp with hp2 | ⟨b'', hb'', rfl⟩
      · obtain ⟨i, t, he, k, hk, _, hk3⟩ := hreal ⟨p, hp2⟩ h r
        simp only at hk
        have hkb : k = b' := by omega
        obtain ⟨c1, c2, c3⟩ := hk3 (by omega)
        obtain ⟨-, w2, w3, w4, -, -⟩ := r1 ⟨p, hp2⟩ i t he
        refine ⟨i, ?_, ?_, ?_, Or.inl ⟨⟨p, hp2⟩, t, he, c1, ?_, ?_⟩⟩
        · rw [o3 p hp hx2 1 le_rfl (by norm_num), hphR p hp2 (1 + 1) (by norm_num)]; exact w2
        · rw [o3 p hp hx2 2 (by norm_num) (by norm_num), hphR p hp2 (2 + 1) (by norm_num)]
          exact w3
        · rw [o3 p hp hx2 3 (by norm_num) (by norm_num), hphR p hp2 (3 + 1) (by norm_num)]
          exact w4
        · rw [c2, hsm r (by omega)]; omega
        · rw [c2, hsm r (by omega)]; omega
      · rw [hxp b'' hb''] at hx2; omega
    · rcases lt_or_ge z (6 * P + 3) with hz3 | hz3
      · exfalso
        rw [hfrS _ (by omega) (by omega), s6 _ (Or.inl (by omega)) (Or.inl (by omega))] at hf
        exact hscr (z - 6 * P) (by omega)
          (by rw [show 6 * P + (z - 6 * P) = z by omega]; exact hf)
      · rw [hstF z hz3 hz] at hf
        obtain ⟨i, hi1, e1, e2, e3⟩ := s3 (z - (6 * P + 3)) (by omega) hf
        refine ⟨i, ?_, ?_, ?_, Or.inr ⟨hi1, hz3⟩⟩
        · rw [hstC z 1 hz3 hz (by norm_num)]; exact e1
        · rw [hstC z 2 hz3 hz (by norm_num)]; exact e2
        · rw [hstC z 3 hz3 hz (by norm_num)]; exact e3
  refine ⟨⟨fun z hz hf => ?_, fun z z' hz hz' hf hf' he => ?_, fun i hi => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨i, e1, e2, e3, hc⟩ := hcls z (by omega) hf
    have hi0 : st i ≠ 0 := by rcases hc with ⟨_, t, _, h2, _⟩ | ⟨h1, _⟩ <;> omega
    refine r1_of X mF (T0 + 4 * z) i (K i) (V i) (by omega) e3 e1 e2 (hX1 i hi0)
      (fun j => (z < 3 * (2 * P) ∧ (z / 3 = b j 0 ∨ z / 3 = b j 1)) ∨ 3 * (2 * P) + 3 ≤ z) ?_
    rcases hc with ⟨p, t, _, _, hz3, hv3⟩ | ⟨_, h6⟩
    · have hbt := hb i t
      left; refine ⟨by omega, ?_⟩
      rcases (by omega : (t : ℕ) = 0 ∨ (t : ℕ) = 1) with ht | ht
      · have : t = 0 := Fin.ext ht
        subst this; left; omega
      · have : t = 1 := Fin.ext ht
        subst this; right; omega
    · right; omega
  · obtain ⟨i, -, -, e3, hc⟩ := hcls z (by omega) hf
    obtain ⟨i', -, -, e3', hc'⟩ := hcls z' (by omega) hf'
    have hii : i = i' := by
      rw [e3, e3'] at he
      exact Fin.ext ((wN_inj (by omega) (by omega)).mp he)
    subst hii
    rcases hc with ⟨p, t, he1, hs1, hz1, hv1⟩ | ⟨hs1, h61⟩ <;>
      rcases hc' with ⟨p', t', he1', hs1', hz1', hv1'⟩ | ⟨hs1', h61'⟩
    · have htt : t = t' := Fin.ext (by omega)
      subst htt
      have hpp : p = p' := τ.injective (Fin.ext (he1.trans he1'.symm))
      subst hpp; omega
    · omega
    · omega
    · have := s5 (z - (6 * P + 3)) (z' - (6 * P + 3)) (by omega) (by omega)
        (by rw [← hstF z h61 (by omega)]; exact hf) (by rw [← hstF z' h61' (by omega)]; exact hf')
        (by rw [← hstC z 3 h61 (by omega) (by norm_num), ← hstC z' 3 h61' (by omega)
          (by norm_num)]; exact he)
      omega
  · have hi0 : st i ≠ 0 := fun h0 => hi (hX0 i h0)
    rcases (by have := hst i; omega : st i = 1 ∨ 2 ≤ st i) with h1 | h23
    · obtain ⟨q, hq, g1, g3⟩ := s4 hact i h1
      refine ⟨6 * P + 3 + q, by omega, ?_, ?_⟩
      · rw [hstF _ (by omega) (by omega), show 6 * P + 3 + q - (6 * P + 3) = q by omega]; exact g1
      · rw [hstC _ 3 (by omega) (by omega) (by norm_num),
          show 6 * P + 3 + q - (6 * P + 3) = q by omega, g3]
        exact hsm _ (by omega)
    · have hst3 := hst i
      let t : Fin 2 := ⟨st i - 2, by omega⟩
      have hst2 : st i = 2 + t := by simp only [t]; omega
      let q := τ.symm ⟨2 * i + t, by omega⟩
      have he : (τ q : ℕ) = 2 * i + t := by simp [q]
      obtain ⟨hr3, -⟩ := r2 q i t he hst2
      have hw7 : mR (cl d q 7) = wN w (mR (cl d q 7)).val :=
        Fin.ext (by rw [hsm _ (by omega)])
      have hv := hb i t
      obtain ⟨h, b', hh, hb', hv'⟩ : ∃ h b', h < 2 ∧ b' < P ∧ b i t = h * P + b' :=
        ⟨b i t / P, b i t % P, by rw [Nat.div_lt_iff_lt_mul hP]; omega, Nat.mod_lt _ hP,
          by have := Nat.div_add_mod (b i t) P; rw [mul_comm] at this; omega⟩
      have hx2 : xf d P mP h (mR (cl d q 7)).val q = 2 * b' := by
        rw [hxr q i t he h _, if_pos ⟨hst2, hw7, by omega, by omega⟩]; omega
      have hO := t2 (h, (mR (cl d q 7)).val) (hL6m h _ hh hr3) b' hb'
      dsimp only [SlotOK, outT] at hO
      obtain ⟨o1, -, o3⟩ := hO
      have hq2 := q.2
      refine ⟨3 * (h * P + b') + (mR (cl d q 7)).val, by omega, o1.2 ⟨q, by omega, hx2⟩, ?_⟩
      rw [o3 q (by omega) hx2 3 (by norm_num) (by norm_num), hphR q q.2 (3 + 1) (by norm_num)]
      rw [(r1 q i t he).2.2.2.1]; exact hsm _ (by omega)
  · rw [t3 a (by omega) (fun x hx b' hb' c hc => by
      have := outT_lt T0 P x.1 x.2 (hL6 x hx).1 (hL6 x hx).2 b' c hb' hc
      unfold outT at *; omega),
      hphF a (by omega), r3 a (by omega), s6 a (by omega) (by omega)]

end OblivRAMLib.CkPlace

end


-- ===== Solutions.OblivRAMLib.CkBuild =====
section

/-! # OblivRAMLib.CkBuild — the build circuit: init pass, `L` peeling rounds, placement

`buildC d n P sp T0 L = initC ++ levsC L ++ placeC`. `build_spec`: on a memory holding the
input array in `[0, 3n)`, the bins in word `5` of the endpoint records (at `d`), and no
flagged scratch slot, if every set `F` of real elements touches at least `|F| - s` bins and
`n < 2^L`, `min(2s, n) ≤ sp`, the table at `T0` satisfies `TabRep`. -/

set_option autoImplicit false

namespace OblivRAMLib.CkBuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkPeel OblivRAMLib.CkPlace

variable {w : ℕ}

/-! ### Rounds -/

noncomputable def levsC (d n B : ℕ) : ℕ → Circuit (Word w)
  | 0 => []
  | L + 1 => levsC d n B L ++ levC d n B

theorem det_levsC (d n B : ℕ) : ∀ L, (levsC (w := w) d n B L).Deterministic
  | 0 => fun g hg => by simp [levsC] at hg
  | L + 1 => det_append (det_levsC d n B L) (det_levC d n B)

theorem arity_levsC (d n B : ℕ) : ∀ L, (levsC (w := w) d n B L).MaxArity 8
  | 0 => fun g hg => by simp [levsC] at hg
  | L + 1 => arity_append (arity_levsC d n B L) (arity_levC d n B)

theorem cost_levsC (d n B : ℕ) : ∀ L, (levsC (w := w) d n B L).cost ≤
    L * (2 * (10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n)) + 32 * (2 * n))
  | 0 => by simp [levsC, cost_nil]
  | L + 1 => by
    simp only [levsC, cost_append]
    have := cost_levsC d n B L
    have := cost_levC (w := w) d n B
    rw [Nat.succ_mul]; omega

theorem step_le3 {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (h : ∀ i, st i ≤ 3) (i : Fin n) :
    step b st i ≤ 3 := by
  unfold step; have := h i; split_ifs <;> omega

theorem iter_le3 {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (h : ∀ i, st i ≤ 3) :
    ∀ L i, iter b L st i ≤ 3
  | 0, i => h i
  | L + 1, i => by
    unfold iter; rw [Function.iterate_succ_apply']
    exact step_le3 b _ (iter_le3 b st h L) i

theorem step_zero_iff {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (i : Fin n) :
    step b st i = 0 ↔ st i = 0 := by
  unfold step
  by_cases h : st i = 1
  · rw [if_pos h, h]; split_ifs <;> simp
  · rw [if_neg h]

theorem iter_zero_iff {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (i : Fin n) :
    ∀ L, iter b L st i = 0 ↔ st i = 0
  | 0 => Iff.rfl
  | L + 1 => by
    have e : iter b (L + 1) st = step b (iter b L st) := by
      unfold iter; rw [Function.iterate_succ_apply']
    rw [e, ← iter_zero_iff b st i L]
    exact step_zero_iff b _ i

theorem levs_spec {n : ℕ} (d B : ℕ) (hw : 2 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B) :
    ∀ (L : ℕ) (st : Fin n → ℕ), (∀ i, st i ≤ 3) → ∀ mem : ℕ → Word w,
      LevInv d K V b st mem →
      LevInv d K V b (iter b L st) (runD (levsC d n B L) mem) ∧
        ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (levsC d n B L) mem a = mem a
  | 0, st, _, mem, h => ⟨h, fun _ _ => rfl⟩
  | L + 1, st, hst, mem, h => by
    obtain ⟨h1, f1⟩ := levs_spec d B hw hB K V b hb L st hst mem h
    obtain ⟨h2, f2⟩ := level_spec d B hw hB K V b hb _ (iter_le3 b st hst L) _ h1
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [levsC, runD_append]
      unfold iter; rw [Function.iterate_succ_apply']; exact h2
    · simp only [levsC, runD_append]; rw [f2 a ha, f1 a ha]

/-! ### Init pass -/

noncomputable def initC (d n : ℕ) : Circuit (Word w) :=
  wpass d 1 (2 * n) (fun _ => []) (fun p _ _ => wN w (p % 2)) ++
  wpass d 2 (2 * n) (fun p => [3 * (p / 2) + 1]) (fun _ _ l => l.getD 0 gz) ++
  wpass d 3 (2 * n) (fun p => [3 * (p / 2) + 2]) (fun _ _ l => l.getD 0 gz) ++
  wpass d 4 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2)) ++
  wpass d 6 (2 * n) (fun p => [3 * (p / 2)])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then wN w 1 else wN w 0)

theorem det_initC (d n : ℕ) : (initC (w := w) d n).Deterministic := by
  unfold initC
  repeat' first | apply det_append | apply det_wpass

theorem arity_initC (d n : ℕ) : (initC (w := w) d n).MaxArity 8 := by
  unfold initC
  repeat' first | apply arity_append
  all_goals apply arity_wpass; intro p; simp

theorem cost_initC (d n : ℕ) : (initC (w := w) d n).cost ≤ 40 * (2 * n) := by
  unfold initC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 1 (2 * n) (fun _ => []) (fun p _ _ => wN w (p % 2))
    (fun p => by simp)
  have h2 := cost_wpass (w := w) d 2 (2 * n) (fun p => [3 * (p / 2) + 1])
    (fun _ _ l => l.getD 0 gz) (fun p => by simp)
  have h3 := cost_wpass (w := w) d 3 (2 * n) (fun p => [3 * (p / 2) + 2])
    (fun _ _ l => l.getD 0 gz) (fun p => by simp)
  have h4 := cost_wpass (w := w) d 4 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (fun p => by simp)
  have h5 := cost_wpass (w := w) d 6 (2 * n) (fun p => [3 * (p / 2)])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then wN w 1 else wN w 0) (fun p => by simp)
  omega

/-- A one-word pass whose sources lie below `d`: value, other words, far cells. -/
theorem wp {d j N : ℕ} {src : ℕ → List ℕ} {φ : ℕ → Word w → List (Word w) → Word w}
    (hj : j < 16) (hs : ∀ p < N, ∀ a ∈ src p, a < d) (mem : ℕ → Word w) :
    (∀ p < N, runD (wpass d j N src φ) mem (cl d p j) = φ p (mem (cl d p j)) ((src p).map mem)) ∧
    (∀ a, a < d → runD (wpass d j N src φ) mem a = mem a) ∧
    (∀ p j', j' < 16 → j' ≠ j → runD (wpass d j N src φ) mem (cl d p j') = mem (cl d p j')) ∧
    (∀ a, d + 16 * N ≤ a → runD (wpass d j N src φ) mem a = mem a) := by
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d j N src φ hj
    (fun p p' _ hp' h => by have := hs p' hp' _ h; unfold cl at this; omega) mem
  refine ⟨a1, fun a ha => f1 a (fun p _ => by unfold cl; omega), fun p j' hj' hne => f1 _
    (fun p' _ h => by unfold cl at h; omega), fun a ha => f1 a (fun p hp => by unfold cl; omega)⟩

theorem init_spec {n : ℕ} (d : ℕ) (hd : 3 * n ≤ d) (mem : ℕ → Word w) :
    (∀ (i : Fin n) (t : Fin 2),
      runD (initC d n) mem (cl d (2 * i + t) 1) = wN w t ∧
      runD (initC d n) mem (cl d (2 * i + t) 2) = mem (3 * i + 1) ∧
      runD (initC d n) mem (cl d (2 * i + t) 3) = mem (3 * i + 2) ∧
      runD (initC d n) mem (cl d (2 * i + t) 4) = wN w i ∧
      runD (initC d n) mem (cl d (2 * i + t) 5) = mem (cl d (2 * i + t) 5) ∧
      runD (initC d n) mem (cl d (2 * i + t) 6) =
        (if mem (3 * i) = wN w 1 then wN w 1 else wN w 0)) ∧
    (∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (initC d n) mem a = mem a) := by
  have hsrc0 : ∀ p < 2 * n, ∀ a ∈ ([] : List ℕ), a < d := by simp
  have hsrc : ∀ c, c < 3 → ∀ p < 2 * n, ∀ a ∈ [3 * (p / 2) + c], a < d := by
    intro c hc p hp a ha; simp only [List.mem_singleton] at ha; omega
  obtain ⟨A1, L1, O1, F1⟩ := wp (j := 1) (N := 2 * n) (φ := fun p _ _ => wN w (p % 2)) (by norm_num)
    hsrc0 mem
  set m1 := runD (wpass d 1 (2 * n) (fun _ => []) (fun p _ _ => wN w (p % 2))) mem
  obtain ⟨A2, L2, O2, F2⟩ := wp (j := 2) (N := 2 * n) (src := fun p => [3 * (p / 2) + 1])
    (φ := fun _ _ l => l.getD 0 gz) (by norm_num) (hsrc 1 (by norm_num)) m1
  set m2 := runD (wpass d 2 (2 * n) (fun p => [3 * (p / 2) + 1]) (fun _ _ l => l.getD 0 gz)) m1
  obtain ⟨A3, L3, O3, F3⟩ := wp (j := 3) (N := 2 * n) (src := fun p => [3 * (p / 2) + 2])
    (φ := fun _ _ l => l.getD 0 gz) (by norm_num) (hsrc 2 (by norm_num)) m2
  set m3 := runD (wpass d 3 (2 * n) (fun p => [3 * (p / 2) + 2]) (fun _ _ l => l.getD 0 gz)) m2
  obtain ⟨A4, L4, O4, F4⟩ := wp (j := 4) (N := 2 * n) (φ := fun p _ _ => wN w (p / 2)) (by norm_num)
    hsrc0 m3
  set m4 := runD (wpass d 4 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))) m3
  obtain ⟨A5, L5, O5, F5⟩ := wp (j := 6) (N := 2 * n) (src := fun p => [3 * (p / 2)])
    (φ := fun _ _ l => if l.getD 0 gz = wN w 1 then wN w 1 else wN w 0) (by norm_num)
    (fun p hp => by simpa using hsrc 0 (by norm_num) p hp) m4
  set m5 := runD (wpass d 6 (2 * n) (fun p => [3 * (p / 2)])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then wN w 1 else wN w 0)) m4
  have hrun : runD (initC d n) mem = m5 := by simp only [initC, runD_append]; rfl
  rw [hrun]
  refine ⟨fun i t => ?_, fun a ha => ?_⟩
  · have hp : 2 * (i : ℕ) + t < 2 * n := by omega
    have hdiv : (2 * (i : ℕ) + t) / 2 = i := by omega
    have hmod : (2 * (i : ℕ) + t) % 2 = t := by omega
    have h3 : ∀ c, c < 3 → 3 * (i : ℕ) + c < d := fun c hc => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [O5 _ 1 (by norm_num) (by norm_num), O4 _ 1 (by norm_num) (by norm_num),
        O3 _ 1 (by norm_num) (by norm_num), O2 _ 1 (by norm_num) (by norm_num), A1 _ hp, hmod]
    · rw [O5 _ 2 (by norm_num) (by norm_num), O4 _ 2 (by norm_num) (by norm_num),
        O3 _ 2 (by norm_num) (by norm_num), A2 _ hp]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, hdiv]
      rw [L1 _ (h3 1 (by norm_num))]
    · rw [O5 _ 3 (by norm_num) (by norm_num), O4 _ 3 (by norm_num) (by norm_num), A3 _ hp]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, hdiv]
      rw [L2 _ (h3 2 (by norm_num)), L1 _ (h3 2 (by norm_num))]
    · rw [O5 _ 4 (by norm_num) (by norm_num), A4 _ hp, hdiv]
    · rw [O5 _ 5 (by norm_num) (by norm_num), O4 _ 5 (by norm_num) (by norm_num),
        O3 _ 5 (by norm_num) (by norm_num), O2 _ 5 (by norm_num) (by norm_num),
        O1 _ 5 (by norm_num) (by norm_num)]
    · rw [A5 _ hp]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, hdiv]
      have h0 : 3 * (i : ℕ) < d := by omega
      rw [L4 _ h0, L3 _ h0, L2 _ h0, L1 _ h0]
  · rcases ha with ha | ha
    · rw [L5 a ha, L4 a ha, L3 a ha, L2 a ha, L1 a ha]
    · rw [F5 a ha, F4 a ha, F3 a ha, F2 a ha, F1 a ha]

end OblivRAMLib.CkBuild

end


-- ===== Solutions.OblivRAMLib.CkBuild2 =====
section

/-! # OblivRAMLib.CkBuild2 — `build_spec`: the build circuit establishes `TabRep` -/

set_option autoImplicit false

namespace OblivRAMLib.CkBuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkLevel OblivRAMLib.CkPeel OblivRAMLib.CkPlace

variable {w : ℕ}

noncomputable def buildC (d n P sp T0 L : ℕ) : Circuit (Word w) :=
  initC d n ++ levsC d n (2 * P) L ++ placeC d n P sp T0

theorem det_buildC (d n P sp T0 L : ℕ) : (buildC (w := w) d n P sp T0 L).Deterministic :=
  det_append (det_append (det_initC d n) (det_levsC d n _ L)) (det_placeC d n P sp T0)

theorem arity_buildC (d n P sp T0 L : ℕ) : (buildC (w := w) d n P sp T0 L).MaxArity 8 :=
  arity_append (arity_append (arity_initC d n) (arity_levsC d n _ L)) (arity_placeC d n P sp T0)

theorem cost_buildC (d n P sp T0 L : ℕ) : (buildC (w := w) d n P sp T0 L).cost ≤
    40 * (2 * n) + L * (2 * (10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n)) + 32 * (2 * n)) +
    (14 * (10 ^ 66 * (2 * n + P) * Nat.clog 2 (2 * n + P)) + 210 * (2 * n + P) + 8 * sp) := by
  simp only [buildC, cost_append]
  have := cost_initC (w := w) d n
  have := cost_levsC (w := w) d n (2 * P) L
  have := cost_placeC (w := w) d n P sp T0
  omega

theorem build_spec {n : ℕ} (d P sp T0 L s : ℕ) (hw1 : 2 * n + 8 ≤ 2 ^ w)
    (hw2 : 2 * P + 8 ≤ 2 ^ w) (hP : 0 < P) (hsp : sp ≤ 2 * n) (hsp2 : 2 * s ≤ sp ∨ n ≤ sp)
    (hT : 3 * n ≤ T0) (hd : T0 + 4 * (6 * P + 3) + 4 * sp ≤ d) (hL : n < 2 ^ L)
    (X : Fin n → OblivHT.Elem w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < 2 * P)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, X i ≠ none) → F.card ≤ (binsOf b F).card + s)
    (mem : ℕ → Word w)
    (hin : ∀ i : Fin n, mem (3 * i) = OblivHT.encElem (X i) 0 ∧
      mem (3 * i + 1) = OblivHT.encElem (X i) 1 ∧ mem (3 * i + 2) = OblivHT.encElem (X i) 2)
    (hb5 : ∀ (i : Fin n) (t : Fin 2), mem (cl d (2 * i + t) 5) = wN w (b i t))
    (hscr : ∀ z < 3, mem (T0 + 4 * (6 * P + z)) ≠ wN w 1) :
    TabRep T0 (2 * P) sp X b (runD (buildC d n P sp T0 L) mem) := by
  classical
  have hone : (wN w 1 : Word w) ≠ OblivRAM.Word.zero w := by
    intro h; have := congrArg Fin.val h
    rw [wN_val (by omega)] at this; simp [OblivRAM.Word.zero] at this
  let st0 : Fin n → ℕ := fun i => if mem (3 * i) = wN w 1 then 1 else 0
  let K : Fin n → Word w := fun i => mem (3 * i + 1)
  let V : Fin n → Word w := fun i => mem (3 * i + 2)
  have hX : ∀ i, (X i = none ↔ st0 i = 0) ∧ (X i ≠ none → X i = some (K i, V i)) := by
    intro i
    obtain ⟨h0, h1, h2⟩ := hin i
    rcases hx : X i with _ | ⟨k, v⟩
    · rw [hx] at h0
      simp only [OblivHT.encElem] at h0
      simp only [st0, h0, if_neg hone.symm]
      exact ⟨trivial, fun h => absurd rfl h⟩
    · rw [hx] at h0 h1 h2
      simp only [OblivHT.encElem, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      have h0' : mem (3 * i) = wN w 1 := h0
      simp only [st0, K, V, h0', h1, h2, if_true]
      refine ⟨by simp, fun _ => ?_⟩
      first | rfl | trivial
  have hst0 : ∀ i, st0 i ≤ 1 := by
    intro i; simp only [st0]; split_ifs <;> omega
  -- init
  obtain ⟨I1, If⟩ := init_spec (w := w) (n := n) d (by omega) mem
  set m1 := runD (initC (w := w) d n) mem with hm1
  have hLev : LevInv d K V b st0 m1 := by
    intro i t
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := I1 i t
    refine ⟨a1, a2, a3, a4, by rw [a5, hb5], ?_⟩
    rw [a6]
    have : code (st0 i) t = st0 i := by unfold code; have := hst0 i; split_ifs <;> omega
    rw [this]; simp only [st0]; split_ifs <;> rfl
  obtain ⟨L1, Lf⟩ := levs_spec (w := w) d (2 * P) (by omega) (by omega) K V b hb L st0
    (fun i => by have := hst0 i; omega) m1 hLev
  set m2 := runD (levsC (w := w) d n (2 * P) L) m1 with hm2
  have hrun : runD (buildC d n P sp T0 L) mem = runD (placeC d n P sp T0) m2 := by
    simp only [buildC, runD_append]; rfl
  rw [hrun]
  set st := iter b L st0
  have hact : nAct st ≤ sp := by
    have h1 : nAct st ≤ 2 * s := active_iter_le b s st0 (fun F hF => hG F (fun i hi h =>
      by have := (hX i).1.mp h; rw [hF i hi] at this; omega)) L hL
    have h2 : nAct st ≤ n := by
      unfold nAct
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    omega
  exact (place_spec d P sp T0 hw1 hw2 hP hsp hd X K V b hb st (iter_le3 b st0
    (fun i => by have := hst0 i; omega) L) (inv_iter b st0 hst0 L) hact
    (fun i h => (hX i).1.mpr ((iter_zero_iff b st0 i L).mp h))
    (fun i h => (hX i).2 (fun h' => h ((iter_zero_iff b st0 i L).mpr ((hX i).1.mp h'))))
    m2 L1 (fun z hz => by
      have e := If (T0 + 4 * (6 * P + z)) (Or.inl (by omega))
      rw [Lf _ (Or.inl (by omega)), e]; exact hscr z hz)).1

end OblivRAMLib.CkBuild

end


-- ===== Solutions.OblivRAMLib.CkPos =====
section

/-! # OblivRAMLib.CkPos — every gate of the Cuckoo circuits touches a cell, so `|c| ≤ cost c` -/

set_option autoImplicit false

namespace OblivRAMLib.CkPos

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin

def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k

variable {W : Type}

theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega

theorem pos_append {c₁ c₂ : Circuit W} (h₁ : PosAr c₁) (h₂ : PosAr c₂) : PosAr (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg

theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg

theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne

theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this

theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g

theorem pos_shiftC (d : ℕ) (c : Circuit W) (h : PosAr c) : PosAr (OptShuffleAux.shiftC c d) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'

variable {w : ℕ}

theorem pos_netC (s : ℕ) (key : Word w → ℕ) {n : ℕ} (cs : List (Comparator n)) :
    PosAr (netC (w := w) s key cs) := by
  unfold netC; apply pos_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply pos_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs
  · unfold cswapC; apply pos_opC; unfold cellsJ; split_ifs <;> simp
  · exact pos_nil

theorem pos_sortR (d N : ℕ) : PosAr (sortR (w := w) d N) :=
  pos_shiftC d _ (pos_netC _ _ _)

theorem pos_sortC (d N : ℕ) : PosAr (sortC (w := w) d N) :=
  pos_shiftC d _ (pos_netC _ _ _)

theorem pos_wpass (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w) :
    PosAr (wpass d j N src φ) := pos_passC _

open OblivRAMLib.CkLevel OblivRAMLib.CkRoute OblivRAMLib.CkStash OblivRAMLib.CkRank
open OblivRAMLib.CkPlace OblivRAMLib.CkBuild

theorem pos_levC (d n B : ℕ) : PosAr (levC (w := w) d n B) := by
  unfold levC p1C p2C p3C p4C
  exact pos_append (pos_append (pos_append (pos_append (pos_append (pos_wpass _ _ _ _ _)
    (pos_sortR _ _)) (pos_wpass _ _ _ _ _)) (pos_wpass _ _ _ _ _)) (pos_sortR _ _))
    (pos_wpass _ _ _ _ _)

theorem pos_levsC (d n B : ℕ) : ∀ L, PosAr (levsC (w := w) d n B L)
  | 0 => pos_nil
  | L + 1 => pos_append (pos_levsC d n B L) (pos_levC d n B)

theorem pos_routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) :
    PosAr (routeC d N1 P κ outT) := by
  unfold routeC keyC markC applyC outC
  exact pos_append (pos_append (pos_append (pos_append (pos_append (pos_wpass _ _ _ _ _)
    (pos_sortR _ _)) (pos_wpass _ _ _ _ _)) (pos_wpass _ _ _ _ _)) (pos_sortR _ _))
    (pos_passC _)

theorem pos_stC (d n sp S0 : ℕ) : PosAr (stC (w := w) d n sp S0) := by
  unfold stC st1C st3C
  exact pos_append (pos_append (pos_wpass _ _ _ _ _) (pos_sortR _ _)) (pos_passC _)

theorem pos_rkC (d n B : ℕ) : PosAr (rkC (w := w) d n B) := by
  unfold rkC rk1C rk3C
  exact pos_append (pos_append (pos_wpass _ _ _ _ _) (pos_sortR _ _)) (pos_wpass _ _ _ _ _)

theorem pos_placeC (d n P sp T0 : ℕ) : PosAr (placeC (w := w) d n P sp T0) := by
  have hr := fun h r => pos_routeC (w := w) d (2 * n + P) P (kap P h r) (outT T0 P h r)
  exact pos_append (pos_append (pos_append (pos_append (pos_append (pos_append (pos_append
    (pos_append (pos_stC d n sp _) (pos_rkC d n _)) (pos_append (pos_wpass _ _ _ _ _)
    (pos_wpass _ _ _ _ _))) (hr 0 0)) (hr 0 1)) (hr 0 2)) (hr 1 0)) (hr 1 1)) (hr 1 2)

theorem pos_initC (d n : ℕ) : PosAr (initC (w := w) d n) := by
  unfold initC
  exact pos_append (pos_append (pos_append (pos_append (pos_wpass _ _ _ _ _)
    (pos_wpass _ _ _ _ _)) (pos_wpass _ _ _ _ _)) (pos_wpass _ _ _ _ _)) (pos_wpass _ _ _ _ _)

theorem pos_buildC (d n P sp T0 L : ℕ) : PosAr (buildC (w := w) d n P sp T0 L) :=
  pos_append (pos_append (pos_initC d n) (pos_levsC d n _ L)) (pos_placeC d n P sp T0)

theorem pos_extC (n d M0 : ℕ) : PosAr (extC (w := w) n d M0) := by
  unfold extC
  exact pos_append (pos_append (pos_append (pos_append (pos_append (pos_passC _)
    (pos_sortC _ _)) (pos_passC _)) (pos_passC _)) (pos_sortC _ _)) (pos_passC _)

end OblivRAMLib.CkPos

end


-- ===== Solutions.OblivRAMLib.Basic =====
section

/-! # OblivRAMLib.Basic — PMF/support lemmas for `Machine.run`, `realRun`, experiments, `Close`. -/

namespace OblivRAMLib

open OblivRAM

variable {w K N : ℕ}

/-! ## `Close` -/

theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this

theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε

theorem close_of_eq {α : Type*} {p q : PMF α} (h : p = q) {ε : ℝ} (hε : 0 ≤ ε) : Close p q ε :=
  h ▸ close_refl p hε

theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε

theorem close_symm {α : Type*} {p q : PMF α} {ε : ℝ} (h : Close p q ε) : Close q p ε := by
  intro E; rw [abs_sub_comm]; exact h E

theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)

/-! ## `Machine.run` equations -/

namespace Machine

theorem run_zero (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) :
    M.run O 0 r m = PMF.pure none := rfl

theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]

theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]

theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]

theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]

theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]

/-- A one-way skip (`sample 1`) is a deterministic register update that costs fuel but no trace. -/
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]

/-- Halting states: every completed run ends in a register file whose step is `halt`. -/
theorem halt_of_mem_support (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → M.step r' = .halt := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · next hs => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hs
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi
    · exact ih _ _ _ _ _ h

/-- The trace of a completed run is shorter than the fuel. -/
theorem trace_length_lt (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → t.length < f := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      have := ih _ _ _ _ _ hi; omega
    · have := ih _ _ _ _ _ h; omega

/-- Fuel monotonicity: once a run surely halts within `f` operations, more fuel changes nothing. -/
theorem run_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w), none ∉ (M.run O f r m).support →
      ∀ f', f ≤ f' → M.run O f' r m = M.run O f r m := by
  intro f
  induction f with
  | zero => intro r m h; simp [Machine.run] at h
  | succ f ih =>
    intro r m h f' hf'
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O _ r m hs, run_succ_halt M O _ r m hs]
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      rw [run_succ_read M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      rw [run_succ_write M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      rw [run_succ_sample M O _ r m hs]
      congr 1; funext i
      exact ih _ _ (by
        intro hn; apply h
        simp only [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, hn⟩) g hfg
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      rw [run_succ_query M O _ r m hs]
      exact ih _ _ h g hfg

end Machine

/-! ## `realRun` and the experiments -/

theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl

theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩

theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]

/-- Histories only grow: every completed history extends the starting one. -/
theorem prefix_of_mem_support_realRun (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M fuel O A T r m h).support → h <+: h' ∧ h'.length = h.length + T := by
  intro T
  induction T with
  | zero => intro r m h h' hh; rw [mem_support_realRun_zero] at hh; cases hh; simp
  | succ T ih =>
    intro r m h h' hh
    obtain ⟨r', m', tr, -, hh⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hh
    refine ⟨(List.prefix_append _ _).trans h1, ?_⟩
    simp at h2; omega

theorem mem_support_realExp (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (realExp M fuel A T).support ↔
      ∃ O, x ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  simp [realExp]

theorem mem_support_idealExp (Sim : ℕ → PMF (List Trace)) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (idealExp Sim A T).support ↔
      ∃ S ∈ (Sim T).support,
        x = some (idealRun A (fun i => S.getD i []) T (fun _ => Word.zero w) []) := by
  simp only [idealExp, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩

/-- `idealRun` only reads the simulated traces at indices `h.length, …, h.length + T - 1`. -/
theorem idealRun_congr (A : Adversary w N) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (D : Fin N → Word w) (h : Hist w),
      (∀ i, h.length ≤ i → i < h.length + T → S i = S' i) →
        idealRun A S T D h = idealRun A S' T D h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' D h hS
    simp only [idealRun]
    rw [hS h.length le_rfl (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)

theorem idealRun_length (A : Adversary w N) (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N → Word w) (h : Hist w), (idealRun A S T D h).length = h.length + T := by
  intro T; induction T with
  | zero => intros; rfl
  | succ T ih => intro D h; simp only [idealRun]; rw [ih]; simp; omega

/-! ## Monotonicity of the cost predicate -/

theorem costBound_mono {M : Machine w K} {fuel : ℕ} {C C' : ℕ → ℝ} {S S' : ℕ}
    (h : CostBound N M fuel C S) (hC : ∀ T, C T ≤ C' T) (hS : S ≤ S') :
    CostBound N M fuel C' S' := by
  intro O A T hh hm
  obtain ⟨h1, h2⟩ := h O A T hh hm
  exact ⟨h1.trans (hC T), fun x hx e he => (h2 x hx e he).trans_le hS⟩

theorem statSecure_mono {M : Machine w K} {fuel : ℕ} {ε ε' : ℕ → ℝ}
    (h : StatSecure N M fuel ε) (hε : ∀ T, ε T ≤ ε' T) : StatSecure N M fuel ε' := by
  obtain ⟨Sim, hS⟩ := h
  exact ⟨Sim, fun A T => close_mono (hS A T) (hε T)⟩

end OblivRAMLib

end


-- ===== Solutions.OblivRAMLib.Det =====
section

/-! # OblivRAMLib.Det — deterministic straight-line execution of machines

`DetExec M O r m r' m' t k`: from registers `r` and memory `m`, the machine performs exactly `k`
operations, each a read, a write, a skip (`sample 1`) or an oracle query (with the fixed oracle
`O`), reaching `(r', m')` with trace `t`. Such executions compose (`trans`, `iter`) and, followed by
a halting state, determine `Machine.run` exactly (`run_eq`). -/

namespace OblivRAMLib

open OblivRAM

variable {w K : ℕ}

inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)

namespace DetExec

variable {M : Machine w K} {O : Oracle w}

theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h

theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)

/-- A deterministic execution followed by a halting state fixes the run, for any larger fuel. -/
theorem run_eq {r m r' m' t k} (h : DetExec M O r m r' m' t k) (hh : M.step r' = .halt) :
    ∀ f, k < f → M.run O f r m = PMF.pure (some (r', m', t)) := by
  induction h with
  | refl r m =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact Machine.run_succ_halt M O g _ _ hh
  | read hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_read M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_write M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_skip M O g _ _ hs, ih hh g (by omega)]
  | query hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_query M O g _ _ hs, ih hh g (by omega)]

/-- Iterating a loop body `n` times, each iteration `c` operations with trace `τ j`. -/
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring

/-- The trace of a deterministic execution has at most `k` events. -/
theorem length_le {r m r' m' t k} (h : DetExec M O r m r' m' t k) : t.length ≤ k := by
  induction h with
  | refl => simp
  | read _ _ ih => simp; omega
  | write _ _ ih => simp; omega
  | skip _ _ ih => omega
  | query _ _ ih => omega

end DetExec

end OblivRAMLib

end


-- ===== Solutions.OblivRAMLib.ScanHT =====
section

/-! # Full-scan hash table: exact (error 0), Build/Extract free, Lookup `4n` accesses.

Registers: `0,1,2` command / answer, `3` phase, `4` element index, `5,6,7` flag/key/value read,
`8` found flag, `9` answer value. Every Lookup reads the three cells of every element and
rewrites the flag cell, zeroing the flag of the element whose key matches. Halting states are
marked by register `2 = 2`, which no command has. -/

namespace OblivRAMLib.ScanHT

open OblivRAM OblivHT

variable {w : ℕ}

abbrev Rg (w : ℕ) := Regs w 1021

def iP : Fin (1021 + 3) := 3
def iI : Fin (1021 + 3) := 4
def iV0 : Fin (1021 + 3) := 5
def iV1 : Fin (1021 + 3) := 6
def iV2 : Fin (1021 + 3) := 7
def iF : Fin (1021 + 3) := 8
def iA : Fin (1021 + 3) := 9

def one (w : ℕ) : Word w := Word.ofNat w 1
def two (w : ℕ) : Word w := Word.ofNat w 2

/-- Match test on the cells just read. -/
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w

instance (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance

def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)

def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)

def rd (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)

def scanHT (w n : ℕ) : Machine w 1021 where
  step r :=
    if r 2 = two w then .halt
    else if r 0 = one w then
      if (r iP).val = 0 then
        if (r iI).val < n then .read (3 * (r iI).val) (rd r iV0 1)
        else .sample 1 Nat.one_pos (fun _ => finL r)
      else if (r iP).val = 1 then .read (3 * (r iI).val + 1) (rd r iV1 2)
      else if (r iP).val = 2 then .read (3 * (r iI).val + 2) (rd r iV2 3)
      else .write (3 * (r iI).val) (if mt r then Word.zero w else r iV0) (afterW r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w))

def elemTrace (i : ℕ) : Trace := [(false, 3 * i), (false, 3 * i + 1), (false, 3 * i + 2), (true, 3 * i)]

def scanTr (n : ℕ) : Trace := (List.range n).flatMap elemTrace

theorem scanTr_length (n : ℕ) : (scanTr n).length = 4 * n := by
  unfold scanTr
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, elemTrace] at ih ⊢; omega

/-! ### Words -/

theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this

theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]


section words
variable (hw : 2 ≤ w)
include hw

theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)

theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_zero' : two w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_one : two w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)

theorem lookupCmd_2_ne_two (kq : Option (Word w)) : lookupCmd kq 2 ≠ two w := by
  cases kq with
  | none => simp only [lookupCmd]; exact fun h => two_ne_zero' hw (by simpa using h.symm)
  | some k => simp only [lookupCmd]; exact fun h => two_ne_one hw (by simpa [one] using h.symm)

theorem lookupCmd_0 (kq : Option (Word w)) : lookupCmd kq 0 = one w := by
  cases kq <;> simp [lookupCmd, one]

/-- The machine's match test on `(flag(U i), key(X i))` is the predicate `M`. -/
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]

end words

/-! ### The lookup loop -/

/-- Element `i` matches the lookup `kq` in the current table `U`. -/
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)

/-- The table after the lookup: matching elements become dummies. -/
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i

def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2

def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i

/-- One loop iteration on (registers, memory), following the machine. -/
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))

def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)


theorem low_ne {i : Fin (1021 + 3)} (hi : i.val < 3) (j : Fin (1021 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega

@[simp] theorem rd_low (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (x : Fin (1021 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]

@[simp] theorem afterW_low (r : Rg w) (x : Fin (1021 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]

section loop

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn

theorem setIn_low' (i : Fin (1021 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]

theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (1021 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (1021 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    -- the three reads
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]

end loop

/-! ### Machine steps -/

section steps
variable {n : ℕ} (r : Rg w)

theorem step_halt (h2 : r 2 = two w) : (scanHT w n).step r = .halt := by simp [scanHT, h2]

theorem step_other (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w)) := by
  simp [scanHT, h2, h0]

variable (h2 : r 2 ≠ two w) (h0 : r 0 = one w)
include h2 h0

theorem step_r0 (hP : (r iP).val = 0) (hlt : (r iI).val < n) :
    (scanHT w n).step r = .read (3 * (r iI).val) (rd r iV0 1) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_pos hlt]

theorem step_fin (hP : (r iP).val = 0) (hlt : ¬ (r iI).val < n) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => finL r) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_neg hlt]

theorem step_r1 (hP : (r iP).val = 1) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 1) (rd r iV1 2) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_pos hP, hI]

theorem step_r2 (hP : (r iP).val = 2) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 2) (rd r iV2 3) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_pos hP, hI]

theorem step_w (hP : (r iP).val = 3) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .write (3 * i) (if mt r then Word.zero w else r iV0) (afterW r) := by
  simp only [scanHT]
  rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), hI]

end steps

@[simp] theorem rd_P (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
theorem rd_I (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (hi : i ≠ iI) :
    rd r i p v iI = r iI := by
  simp only [rd]; rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_of_ne hi.symm]

section lookup

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn

theorem body_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < n)
    (h2 : p.1 2 ≠ two w) (h0 : p.1 0 = one w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanHT w n) O p.1 p.2 (body p).1 (body p).2 (elemTrace j) 4 := by
  set i := (p.1 iI).val with hi
  set r1 := rd p.1 iV0 1 (p.2 (3 * i))
  set r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  set r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  have hPv : (p.1 iP).val = 0 := by rw [hP]; rfl
  have s1 := step_r0 p.1 h2 h0 (n := n) hPv (by omega)
  have l1 : ∀ x : Fin (1021 + 3), x.val < 3 → r1 x = p.1 x := fun x hx => rd_low _ _ _ _ x hx (by simp [iV0])
  have l2 : ∀ x : Fin (1021 + 3), x.val < 3 → r2 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV1])).trans (l1 x hx)
  have l3 : ∀ x : Fin (1021 + 3), x.val < 3 → r3 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV2])).trans (l2 x hx)
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have s2 := step_r1 r1 (by rw [l1 2 (by decide)]; exact h2) (by rw [l1 0 (by decide)]; exact h0)
    (n := n) (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]) i I1
  have s3 := step_r2 r2 (by rw [l2 2 (by decide)]; exact h2) (by rw [l2 0 (by decide)]; exact h0)
    (n := n) (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]) i I2
  have s4 := step_w r3 (by rw [l3 2 (by decide)]; exact h2) (by rw [l3 0 (by decide)]; exact h0)
    (n := n) (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]) i I3
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [elemTrace]; omega) rfl

theorem lookup_run (O : Oracle w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
    (X U : Fin n → Elem w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hm : MemInv X U m) (hs : Sub U X) :
    ∃ r' m', (scanHT w n).run O (4 * n + 2) (setIn r (lookupCmd kq)) m =
        PMF.pure (some (r', m', scanTr n)) ∧
      r' iP = Word.zero w ∧ r' iI = Word.zero w ∧ r' iF = Word.zero w ∧
      MemInv X (U' kq U) m' ∧
      (answer r' = none ↔ ¬ ∃ i, Mt kq U i) ∧
      (∀ a, answer r' = some a → ∃ i k, kq = some k ∧ U i = some (k, a)) := by
  have hinv := inv hw hn kq r m X U hP hI hF hm hs
  set rs := setIn r (lookupCmd kq)
  have hrs2 : rs 2 ≠ two w := by
    simp only [rs]; rw [setIn_low' hw hn kq r 2 (by decide)]; exact lookupCmd_2_ne_two hw kq
  have hrs0 : rs 0 = one w := by simp only [rs]; rw [setIn_low' hw hn kq r 0 (by decide)]; exact lookupCmd_0 hw kq
  have hloop := DetExec.iter (M := scanHT w n) (O := O) (fun j => (st (rs, m) j).1)
    (fun j => (st (rs, m) j).2) elemTrace 4 n (fun j hj => by
      obtain ⟨h0, hP', hI', -⟩ := hinv j hj.le
      exact body_exec hw hn O (st (rs, m) j) j hj (by rw [h0 2 (by decide)]; exact hrs2)
        (by rw [h0 0 (by decide)]; exact hrs0) hP' (by rw [hI']; exact ofNat_val (by omega)))
  obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := hinv n le_rfl
  set pn := st (rs, m) n
  have hfin := step_fin (n := n) pn.1 (by rw [h0 2 (by decide)]; exact hrs2)
    (by rw [h0 0 (by decide)]; exact hrs0) (by rw [hP']; rfl)
    (by rw [hI', ofNat_val hn]; exact lt_irrefl n)
  have hhalt : (scanHT w n).step (finL pn.1) = .halt := step_halt _ (by simp [finL, iP, iI, iF])
  have hex := (hloop.trans (DetExec.skip hfin (DetExec.refl _ _)))
  refine ⟨finL pn.1, pn.2, hex.run_eq hhalt _ (by omega) |>.trans (by simp [scanTr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmf i, if_pos i.isLt]
    · rw [hmo _ (by omega)]; exact (hm i).2.1
    · rw [hmo _ (by omega)]; exact (hm i).2.2
  · have hans : answer (finL pn.1) = if pn.1 iF = one w then some (pn.1 iA) else none := by
      unfold answer
      have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
        simp [finL, iP, iI, iF]
      have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
      rw [e0, e1]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd h2.symm (one_ne_zero' hw)
      · rfl
    rw [hans]
    by_cases h : pn.1 iF = one w
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_not]
      obtain ⟨i, -, hi⟩ := hFiff.mp h; exact ⟨i, hi⟩
    · rw [if_neg h]; simp only [true_iff]
      rintro ⟨i, hi⟩; exact h (hFiff.mpr ⟨i, i.isLt, hi⟩)
  · intro a ha
    have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
      simp [finL, iP, iI, iF]
    have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
    unfold answer at ha
    rw [e0, e1] at ha
    by_cases h : pn.1 iF = one w
    · rw [if_pos h] at ha
      have hone : one w = Word.ofNat w 1 := rfl
      rw [if_pos hone] at ha
      obtain ⟨i, -, k, hk, hU⟩ := hFA h
      exact ⟨i, k, hk, (Option.some.inj ha) ▸ hU⟩
    · rw [if_neg h, if_neg (fun h' => one_ne_zero' hw h'.symm)] at ha
      cases ha

end lookup

/-! ### Functionality lemmas -/

section func
variable {n : ℕ}

theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩

theorem unvisited_none_or (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) :
    unvisited I Q i = none ∨ unvisited I Q i = I i := by
  classical
  unfold unvisited
  rcases I i with _ | ⟨k', v'⟩
  · simp
  · simp only; split_ifs <;> simp

theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp

theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp

theorem U'_unvisited (I : Fin n → Elem w) (Q : List (Option (Word w))) (π : Equiv.Perm (Fin n))
    (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q) :
    U' kq (unvisited I Q ∘ π) = unvisited I (Q ++ [kq]) ∘ π := by
  classical
  funext i
  simp only [U', Function.comp]
  have hM : Mt kq (unvisited I Q ∘ π) i ↔ ∃ k v, kq = some k ∧ I (π i) = some (k, v) := by
    unfold Mt; simp only [Function.comp, unvisited_some]
    constructor
    · rintro ⟨k, v, hk, h, -⟩; exact ⟨k, v, hk, h⟩
    · rintro ⟨k, v, hk, h⟩; exact ⟨k, v, hk, h, hkq k hk⟩
  by_cases hm : Mt kq (unvisited I Q ∘ π) i
  · rw [if_pos hm]
    obtain ⟨k, v, rfl, h⟩ := hM.mp hm
    unfold unvisited; rw [h]; simp
  · rw [if_neg hm]
    unfold unvisited
    rcases h : I (π i) with _ | ⟨k', v'⟩
    · rfl
    · simp only [List.mem_append, List.mem_singleton]
      have : ¬ some k' = kq := by
        rintro rfl; exact hm (hM.mpr ⟨k', v', rfl, h⟩)
      by_cases hq : some k' ∈ Q
      · simp [hq]
      · simp [hq, this]

/-- The scan's answer is the functionality's answer, for a fresh query. -/
theorem answer_eq (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q)
    (ans : Option (Word w))
    (h1 : ans = none ↔ ¬ ∃ i, Mt kq (unvisited I Q ∘ π) i)
    (h2 : ∀ x, ans = some x → ∃ i k, kq = some k ∧ (unvisited I Q ∘ π) i = some (k, x)) :
    ans = idealAnswer I kq := by
  classical
  cases kq with
  | none =>
    simp only [idealAnswer]
    apply h1.mpr
    rintro ⟨i, k, v, hk, -⟩; cases hk
  | some k =>
    simp only [idealAnswer]
    split_ifs with hex
    · have hc := Classical.choose_spec (Classical.choose_spec hex)
      have hne : ans ≠ none := by
        intro hn
        apply h1.mp hn
        obtain ⟨j, v, hj⟩ := hex
        refine ⟨π.symm j, k, v, rfl, ?_⟩
        simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
        exact ⟨hj, hkq k rfl⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, k', hk', hU⟩ := h2 x hx
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      have := hI _ _ _ _ _ hU.1 hc
      have hU1 := hU.1
      rw [this, hc] at hU1
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hU1
      rw [hx, hU1]
    · apply h1.mpr
      rintro ⟨i, k', v, hk', hU⟩
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      exact hex ⟨π i, v, hU.1⟩

end func

/-! ### Build, Extract, and the experiments -/

section exp

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn

def RegInv (r : Rg w) : Prop := r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w

theorem other_run (O : Oracle w) (r : Rg w) (m : Mem w) (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).run O (4 * n + 2) r m = PMF.pure (some (Function.update r 2 (two w), m, [])) :=
  (DetExec.skip (step_other r h2 h0) (DetExec.refl _ _)).run_eq
    (step_halt _ (by simp)) _ (by omega)

theorem build_run (O : Oracle w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn (fun _ => Word.zero w) buildCmd) m =
      PMF.pure (some (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp only [setIn, buildCmd]; simp; exact (two_ne_zero' hw).symm
  · simp only [setIn, buildCmd]; simp; exact (one_ne_zero' hw).symm

theorem build_regInv : RegInv (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setIn, iP, iI, iF]

theorem extract_run (O : Oracle w) (r : Rg w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn r extractCmd) m =
      PMF.pure (some (Function.update (setIn r extractCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp [setIn, extractCmd]; exact (two_ne_zero' hw).symm
  · simp [setIn, extractCmd, one]
    exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)

theorem readArr_eq (X U : Fin n → Elem w) (m : Mem w) (hm : MemInv X U m) (hs : Sub U X) :
    readArr n m = U := by
  funext i
  have h0 : m (3 * i + ((0 : Fin 3) : ℕ)) = encElem (U i) 0 := by simpa using (hm i).1
  have h1 : m (3 * i + ((1 : Fin 3) : ℕ)) = encElem (X i) 1 := by simpa using (hm i).2.1
  have h2 : m (3 * i + ((2 : Fin 3) : ℕ)) = encElem (X i) 2 := by simpa using (hm i).2.2
  unfold readArr decElem
  dsimp only
  simp only [h0, h1, h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := fun h => one_ne_zero' hw h.symm
  rcases hs i with h | h
  · rw [h]; simp [encElem, hz]
  · rcases hU : U i with _ | ⟨k, v⟩
    · simp [encElem, hz]
    · rw [hU] at h; rw [← h]; simp [encElem]

theorem loadArr_inv (X : Fin n → Elem w) : MemInv X X (loadArr X) := by
  intro i
  have hi := i.isLt
  have key : ∀ j (hj : j < 3), loadArr X (3 * i + j) = encElem (X i) ⟨j, hj⟩ := by
    intro j hj
    simp only [loadArr]
    rw [dif_pos (by omega)]
    have e1 : (⟨(3 * i + j) / 3, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    have e2 : (⟨(3 * i + j) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨j, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩

/-- Lookups, any adversary: deterministic, fixed traces. -/
theorem lookups_gen (O : Oracle w) (a : OblivHT.Adversary w n) (X : Fin n → Elem w) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w) (U : Fin n → Elem w),
      RegInv r → MemInv X U m → Sub U X →
      ∃ r' m' L, realLookups (scanHT w n) (4 * n + 2) O a T r m h = PMF.pure (some (r', m', h ++ L)) ∧
        L.length = T ∧ (∀ x ∈ L, x.2 = scanTr n) := by
  intro T
  induction T with
  | zero => intro r m h U _ _ _; exact ⟨r, m, [], by simp [realLookups], rfl, by simp⟩
  | succ T ih =>
    intro r m h U ⟨hP, hI, hF⟩ hm hs
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, -, -⟩ :=
      lookup_run hw hn O (a.next h) r m X U hP hI hF hm hs
    have hs1 : Sub (U' (a.next h) U) X := by
      intro i; unfold U'; split_ifs
      · left; rfl
      · exact hs i
    obtain ⟨r2, m2, L, hL, hlen, htr⟩ := ih r1 m1 _ _ ⟨hP1, hI1, hF1⟩ hm1 hs1
    refine ⟨r2, m2, (answer r1, scanTr n) :: L, ?_, by simp [hlen], ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hL]; simp
    · intro x hx; simp at hx; rcases hx with rfl | hx
      · rfl
      · exact htr x hx

/-- Lookups, valid adversary: the history is the ideal one. -/
theorem lookups_valid (O : Oracle w) (a : OblivHT.Adversary w n) (ha : Valid a)
    (π : Equiv.Perm (Fin n)) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w),
      RegInv r → MemInv (a.input ∘ π) (unvisited a.input (queried a h) ∘ π) m →
      ∃ r' m', realLookups (scanHT w n) (4 * n + 2) O a T r m h =
          PMF.pure (some (r', m', idealLookups a (fun _ => scanTr n) T h)) ∧
        MemInv (a.input ∘ π)
          (unvisited a.input (queried a (idealLookups a (fun _ => scanTr n) T h)) ∘ π) m' := by
  intro T
  induction T with
  | zero => intro r m h _ hm; exact ⟨r, m, by simp [realLookups, idealLookups], hm⟩
  | succ T ih =>
    intro r m h ⟨hP, hI, hF⟩ hm
    have hs : Sub (unvisited a.input (queried a h) ∘ π) (a.input ∘ π) :=
      fun i => unvisited_none_or _ _ _
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, hA1, hA2⟩ :=
      lookup_run hw hn O (a.next h) r m _ _ hP hI hF hm hs
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    have hans := answer_eq a.input ha.1 (queried a h) π (a.next h) hkq _ hA1 hA2
    rw [U'_unvisited _ _ _ _ hkq] at hm1
    set x := (idealAnswer a.input (a.next h), scanTr n)
    have hq : queried a (h ++ [x]) = queried a h ++ [a.next h] := queried_snoc a h x
    rw [← hq] at hm1
    obtain ⟨r2, m2, hL, hm2⟩ := ih r1 m1 (h ++ [x]) ⟨hP1, hI1, hF1⟩ hm1
    refine ⟨r2, m2, ?_, ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hans]; exact hL
    · exact hm2

end exp

theorem idealLookups_congr {n : ℕ} (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (h : LHist w),
      (∀ i, h.length < i → i ≤ h.length + T → S i = S' i) →
        idealLookups a S T h = idealLookups a S' T h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' h hS
    simp only [idealLookups]
    rw [hS (h.length + 1) (by omega) (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)

theorem simList_getD (x : Trace) (T i : ℕ) :
    (([] : Trace) :: (List.replicate T x ++ [[]])).getD i [] =
      if i = 0 then [] else if i ≤ T then x else [] := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases h : i < T
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h, show i + 1 ≤ T by omega]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_replicate]
      rcases Nat.lt_or_ge (i - T) 1 with h' | h'
      · have : i - T = 0 := by omega
        rw [this]; simp [show ¬ i + 1 ≤ T by omega]
      · simp [List.getD_eq_getElem?_getD, show ¬ i + 1 ≤ T by omega]

/-- **Full-scan hash table.** For `2 ≤ w` and `n < 2^w`: exact security (error `0`), Build and
Extract cost `0`, each Lookup `4n`. -/
theorem scan_ht (w n : ℕ) (hw : 2 ≤ w) (hn : n < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ), HTCost n M fuel 0 (4 * n) 0 ∧ HTSecure n M fuel 0 := by
  refine ⟨scanHT w n, 4 * n + 2, ?_, ?_⟩
  · intro O a T π x hx
    obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
      (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) (loadArr (a.input ∘ π)) []
      (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _) (fun i => Or.inr rfl)
    simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [Option.some.injEq] at hx
    subst hx
    refine ⟨by simp, fun p hp => ?_, by simp⟩
    simp only [List.nil_append] at hp
    rw [htr p hp, scanTr_length]; push_cast; rfl
  · refine ⟨fun T => PMF.pure ([] :: (List.replicate T (scanTr n) ++ [[]])), fun a T ha => ?_⟩
    set H := idealLookups a (fun _ => scanTr n) T []
    have hreal : ∀ O π, realWith (scanHT w n) (4 * n + 2) O a T π =
        PMF.pure (some ([], H, unvisited a.input (queried a H) ∘ π, [])) := by
      intro O π
      have h0 : MemInv (a.input ∘ π) (unvisited a.input (queried a []) ∘ π) (loadArr (a.input ∘ π)) := by
        have : queried a ([] : LHist w) = [] := rfl
        rw [this, unvisited_nil]; exact loadArr_inv hw hn _
      obtain ⟨r2, m2, hL, hm2⟩ := lookups_valid hw hn O a ha π T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) _ [] (build_regInv hw hn) h0
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map]
      rw [readArr_eq hw hn _ _ m2 hm2 (fun i => unvisited_none_or _ _ _)]
    apply OblivRAMLib.close_of_eq _ le_rfl
    simp only [OblivHT.realExp, hreal, OblivHT.idealExp, PMF.pure_bind]
    rw [PMF.bind_const]
    have hS : idealLookups a (fun i => (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD i []) T [] = H := by
      apply idealLookups_congr
      intro i hi1 hi2
      simp at hi1 hi2
      rw [simList_getD, if_neg (by omega), if_pos hi2]
    have g0 : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD 0 [] = [] := by simp
    have gT : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD (T + 1) [] = [] := by
      rw [simList_getD, if_neg (by omega), if_neg (by omega)]
    rw [hS, g0, gT]
    have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a : PMF (Fin n → Fin n)) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun a : Equiv.Perm (Fin n) => ⇑a) :=
      PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp]
    exact PMF.bind_pure_comp _ _

end OblivRAMLib.ScanHT

end


-- ===== Solutions.OptBins.Multinomial =====
section

namespace OptBinsSol

open Finset OptBins

lemma load_eq_sum {n B : ℕ} (f : Fin n → Fin B) (j : Fin B) :
    load f j = ∑ i, if f i = j then 1 else 0 := by
  unfold load; rw [Finset.card_filter]

lemma load_cons {n B : ℕ} (a : Fin B) (g : Fin n → Fin B) (j : Fin B) :
    load (Fin.cons a g : Fin (n + 1) → Fin B) j = load g j + if a = j then 1 else 0 := by
  rw [load_eq_sum, load_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_load {n B : ℕ} (f : Fin n → Fin B) : ∑ j, load f j = n := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))]
  simp

/-- the number of throws with load vector `L` -/
noncomputable def cnt (n B : ℕ) (L : Fin B → ℕ) : ℕ :=
  (univ.filter fun f : Fin n → Fin B => load f = L).card

lemma cnt_succ (n B : ℕ) (L : Fin B → ℕ) :
    cnt (n + 1) B L = ∑ a : Fin B, if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0 := by
  unfold cnt
  rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (load (Fin.consEquiv (fun _ : Fin (n+1) => Fin B) (a, g)) = L) ↔
        load g = L - Pi.single a 1 := by
      change load (Fin.cons a g : Fin (n+1) → Fin B) = L ↔ _
      constructor
      · intro h; funext j
        have hj' := congrFun h j
        rw [load_cons] at hj'
        by_cases hj : a = j
        · subst hj; simp at hj' ⊢; omega
        · simp [hj, Pi.single_apply, Ne.symm hj] at hj' ⊢; omega
      · intro h; funext j; rw [load_cons, h]
        by_cases hj : a = j
        · subst hj; simp; omega
        · simp [hj, Pi.single_apply, Ne.symm hj]
    simp only [this]
  · apply Finset.sum_eq_zero
    intro g _
    rw [if_neg]
    intro h
    have := congrFun h a
    change load (Fin.cons a g : Fin (n+1) → Fin B) a = L a at this
    rw [load_cons, if_pos rfl] at this
    exact ha (by rw [← this]; exact Nat.le_add_left 1 _)

lemma cnt_mul (n B : ℕ) : ∀ L : Fin B → ℕ, ∑ j, L j = n →
    cnt n B L * ∏ j, (L j).factorial = n.factorial := by
  induction n with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      funext j; exact (Finset.sum_eq_zero_iff.mp hL) j (mem_univ _)
    subst hL0
    unfold cnt
    simp only [Pi.zero_apply, Nat.factorial_zero, prod_const_one, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; funext j; simp [load]
  | succ n ih =>
    intro L hL
    rw [cnt_succ, Finset.sum_mul]
    have key : ∀ a : Fin B, (if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0) *
        ∏ j, (L j).factorial = n.factorial * L a := by
      intro a
      split_ifs with ha
      · obtain ⟨L', hL'⟩ : ∃ L' : Fin B → ℕ, L' = L - Pi.single a 1 := ⟨_, rfl⟩
        rw [← hL']
        have hLj : ∀ j, L' j = L j - if j = a then 1 else 0 := by
          intro j; rw [hL']; by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        have hprod : ∏ j, (L j).factorial = L a * ∏ j, (L' j).factorial := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a),
            ← Finset.mul_prod_erase univ (fun j => (L' j).factorial) (mem_univ a)]
          have h1 : ∏ x ∈ univ.erase a, (L x).factorial =
              ∏ x ∈ univ.erase a, (L' x).factorial := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have : x ≠ a := Finset.ne_of_mem_erase hx
            rw [hLj x, if_neg this, Nat.sub_zero]
          rw [h1, hLj a, if_pos rfl, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
        have hsum : ∑ j, L' j = n := by
          have e : ∀ j, L j = L' j + if j = a then 1 else 0 := by
            intro j; rw [hLj j]; by_cases hj : j = a
            · subst hj; simp; omega
            · simp [hj]
          have : ∑ j, L j = ∑ j, L' j + 1 := by
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
            simp
          omega
        rw [hprod, mul_left_comm, ih _ hsum, mul_comm]
      · simp; omega
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, hL, Nat.factorial_succ]
    ring

open OblivCircuit in
theorem load_mult_real (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n := by
  classical
  unfold uprob
  have h := cnt_mul n B L hL
  unfold cnt at h
  have hp : (0 : ℝ) < ∏ j, ((L j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_left_inj' (by positivity), eq_div_iff hp.ne']
  have h' : ((Finset.univ.filter fun f : Fin n → Fin B => load f = L).card : ℝ) *
      ∏ j, ((L j).factorial : ℝ) = n.factorial := by exact_mod_cast h
  convert h' using 3
  congr 1
  ext f
  simp

end OptBinsSol

end


-- ===== Solutions.OptBins.BinSplit =====
section

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    uprob E = uprob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma uprob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    uprob E = 0 := by
  classical
  unfold uprob
  rw [Finset.filter_false_of_mem (fun ω _ => h ω)]
  simp

lemma inner_sum {m : ℕ} (b : Fin (m + m)) :
    (∑ j : Fin m, if b = Fin.castAdd m j then 1 else 0) = if (b : ℕ) < m then 1 else 0 := by
  refine Fin.addCases (fun j0 => ?_) (fun j0 => ?_) b
  · have : ∀ j : Fin m, (Fin.castAdd m j0 = Fin.castAdd m j) ↔ (j0 = j) := fun j =>
      (Fin.castAdd_injective m m).eq_iff
    simp only [this, Finset.sum_ite_eq, mem_univ, if_true, Fin.val_castAdd, j0.isLt]
  · have : ∀ j : Fin m, Fin.natAdd m j0 ≠ Fin.castAdd m j := by
      intro j h; have := congrArg Fin.val h; simp at this; omega
    simp only [this, if_false, Finset.sum_const_zero, Fin.val_natAdd]
    rw [if_neg]; omega

lemma lowCount_eq_sum {n m : ℕ} (f : Fin n → Fin (m + m)) :
    lowCount f = ∑ j, lowLoads f j := by
  unfold lowCount lowLoads
  simp only [load_eq_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (inner_sum (f i)).symm

lemma sum_low_high {n m : ℕ} (f : Fin n → Fin (m + m)) :
    ∑ j, lowLoads f j + ∑ j, highLoads f j = n := by
  have := sum_load f
  rw [Fin.sum_univ_add] at this
  exact this

lemma load_eq_append_iff {n m : ℕ} (f : Fin n → Fin (m + m)) (L₁ L₂ : Fin m → ℕ) :
    load f = Fin.append L₁ L₂ ↔ lowLoads f = L₁ ∧ highLoads f = L₂ := by
  constructor
  · intro h
    constructor <;> funext j
    · simp only [lowLoads, h, Fin.append_left]
    · simp only [highLoads, h, Fin.append_right]
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact congrFun h1 j
    · rw [Fin.append_right]; exact congrFun h2 j

theorem bin_split_real (n m x : ℕ) (hm : 0 < m) (hx : x ≤ n) (L₁ L₂ : Fin m → ℕ) :
    uprob (fun f : Fin n → Fin (m + m) =>
        lowCount f = x ∧ lowLoads f = L₁ ∧ highLoads f = L₂)
      = ((n.choose x : ℝ) / 2 ^ n)
        * uprob (fun g : Fin x → Fin m => load g = L₁)
        * uprob (fun h : Fin (n - x) → Fin m => load h = L₂) := by
  by_cases h1 : ∑ j, L₁ j = x
  · by_cases h2 : ∑ j, L₂ j = n - x
    · rw [uprob_congr (F := fun f : Fin n → Fin (m + m) => load f = Fin.append L₁ L₂)]
      swap
      · intro f
        rw [load_eq_append_iff]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; rw [lowCount_eq_sum, h.1, h1]
      have hs : ∑ j, Fin.append L₁ L₂ j = n := by
        rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; omega
      rw [load_mult_real n (m + m) (by omega) _ hs, load_mult_real x m hm L₁ h1,
        load_mult_real (n - x) m hm L₂ h2]
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hc : (n.choose x : ℝ) * x.factorial * (n - x).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
      have hp1 : (0 : ℝ) < ∏ j, ((L₁ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hp2 : (0 : ℝ) < ∏ j, ((L₂ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have hpow : (m : ℝ) ^ n = (m : ℝ) ^ x * (m : ℝ) ^ (n - x) := by
        rw [← pow_add, Nat.add_sub_cancel' hx]
      rw [← hc]
      push_cast
      rw [show ((m : ℝ) + m) = 2 * m by ring, mul_pow, hpow]
      field_simp
    · have hz : uprob (fun h : Fin (n - x) → Fin m => load h = L₂) = 0 :=
        uprob_eq_zero fun h hh => h2 (by rw [← hh, sum_load])
      rw [hz, mul_zero]
      apply uprob_eq_zero
      rintro f ⟨hc, hl, hh⟩
      apply h2
      have := sum_low_high f
      rw [← lowCount_eq_sum, hc, hh] at this
      omega
  · have hz : uprob (fun g : Fin x → Fin m => load g = L₁) = 0 :=
      uprob_eq_zero fun g hg => h1 (by rw [← hg, sum_load])
    rw [hz, mul_zero, zero_mul]
    apply uprob_eq_zero
    rintro f ⟨hc, hl, -⟩
    apply h1
    rw [← hl, ← lowCount_eq_sum, hc]

end OptBinsSol

end


-- ===== Solutions.OptBins.Chernoff =====
section

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω

lemma uprob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : uprob E ≤ 1 := by
  classical
  unfold uprob
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_univ _

lemma uprob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ uprob E := by
  classical
  unfold uprob; positivity

lemma mgf_sum {n B : ℕ} (j : Fin B) (t : ℝ) :
    ∑ f : Fin n → Fin B, Real.exp (t * load f j) = ((B : ℝ) + (Real.exp t - 1)) ^ n := by
  classical
  have h1 : ∀ f : Fin n → Fin B, Real.exp (t * load f j) =
      ∏ i, Real.exp (if f i = j then t else 0) := by
    intro f
    rw [← Real.exp_sum, load_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin B) => Real.exp (if b = j then t else 0))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : ∀ b : Fin B, Real.exp (if b = j then t else 0) =
      1 + if b = j then Real.exp t - 1 else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma tail_generic {n B : ℕ} (hB : 0 < B) (j : Fin B) (s a : ℝ) :
    uprob (fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
      ≤ Real.exp (-(s * a)) * Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
  classical
  unfold uprob
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set S := (univ.filter fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
  have hcard : (S.card : ℝ) * Real.exp (s * a) ≤ ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [← mgf_sum j s]
    calc (S.card : ℝ) * Real.exp (s * a) = ∑ f ∈ S, Real.exp (s * a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, Real.exp (s * load f j) := by
          refine Finset.sum_le_sum fun f hf => ?_
          simp only [S, mem_filter, mem_univ, true_and] at hf
          exact Real.exp_le_exp.2 hf
      _ ≤ ∑ f, Real.exp (s * load f j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have hpos : (0 : ℝ) < (B : ℝ) + (Real.exp s - 1) := by
    have := Real.exp_pos s
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hy : (1 : ℝ) + (Real.exp s - 1) / B ≤ Real.exp ((Real.exp s - 1) / B) := by
    have := Real.add_one_le_exp ((Real.exp s - 1) / B); linarith
  have hy0 : (0 : ℝ) ≤ 1 + (Real.exp s - 1) / B := by
    rw [show (1 : ℝ) + (Real.exp s - 1) / B = ((B : ℝ) + (Real.exp s - 1)) / B by
      field_simp]
    positivity
  have hpow : ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n
      ≤ Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
    rw [← div_pow, show ((B : ℝ) + (Real.exp s - 1)) / B = 1 + (Real.exp s - 1) / B by
      field_simp]
    calc (1 + (Real.exp s - 1) / B) ^ n ≤ (Real.exp ((Real.exp s - 1) / B)) ^ n :=
          pow_le_pow_left₀ hy0 hy n
      _ = Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hea := Real.exp_pos (s * a)
  push_cast
  have hS : (S.card : ℝ) ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hea]; exact hcard
  calc (S.card : ℝ) / (B : ℝ) ^ n
      ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n :=
        div_le_div_of_nonneg_right hS (by positivity)
    _ = Real.exp (-(s * a)) * (((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

theorem chernoff_upper {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (1 + δ) * ((n : ℝ) / B) ≤ (load f j : ℝ))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set L := Real.log (1 + δ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have heL : Real.exp L = 1 + δ := Real.exp_log (by linarith)
  refine (uprob_mono (F := fun f : Fin n → Fin B => L * ((1 + δ) * μ) ≤ L * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonneg_left hf hL0).trans ?_
  refine (tail_generic hB j L ((1 + δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, heL]
  have hlog : 2 * δ / (δ + 2) ≤ L := Real.le_log_one_add_of_nonneg hδ0
  have h3 : δ + δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (δ + 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have key : δ - (1 + δ) * L ≤ -(δ ^ 2) / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)]
  nlinarith [mul_le_mul_of_nonneg_left key hμ0]

lemma exp_neg_le_quad {δ : ℝ} (hδ : 0 ≤ δ) : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hδ
  have h1 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-δ)
  have hpq : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by nlinarith [sq_nonneg (δ ^ 2)]
  have hp0 : 0 ≤ 1 - δ + δ ^ 2 / 2 := by nlinarith [sq_nonneg (δ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hq hp0, mul_le_mul_of_nonneg_left hpq hp.le]

theorem chernoff_lower {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (load f j : ℝ) ≤ (1 - δ) * ((n : ℝ) / B))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 2) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  refine (uprob_mono (F := fun f : Fin n → Fin B =>
      (-δ) * ((1 - δ) * μ) ≤ (-δ) * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonpos_left hf (by linarith)).trans ?_
  refine (tail_generic hB j (-δ) ((1 - δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have := exp_neg_le_quad hδ0
  nlinarith [mul_le_mul_of_nonneg_left this hμ0]

end OptBinsSol

end


-- ===== Solutions.OptBins.MaxLoad =====
section

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)

lemma uprob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    uprob (fun ω => E ω ∨ F ω) ≤ uprob E + uprob F := by
  have := uprob_exists_le (fun (b : Bool) ω => if b then E ω else F ω)
  rw [Fintype.sum_bool] at this
  simp only [if_true, Bool.false_eq_true, if_false] at this
  refine le_trans (uprob_mono fun ω h => ?_) this
  rcases h with h | h
  · exact ⟨true, by simpa using h⟩
  · exact ⟨false, by simpa using h⟩

theorem max_load_real (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uprob (fun f : Fin n → Fin B =>
        ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|)
      ≤ 2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have he : Real.exp (-(δ ^ 2) * μ / 2) ≤ Real.exp (-(δ ^ 2) * μ / 3) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ δ ^ 2 * μ := by positivity
    linarith
  calc uprob (fun f : Fin n → Fin B => ∃ j, δ * μ < |(load f j : ℝ) - μ|)
      ≤ uprob (fun f : Fin n → Fin B => ∃ j,
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) := by
        apply uprob_mono
        rintro f ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rcases lt_abs.mp hj with h | h
        · left; linarith
        · right; linarith
    _ ≤ ∑ j : Fin B, uprob (fun f : Fin n → Fin B =>
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) :=
        uprob_exists_le (fun j f => (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ)
    _ ≤ ∑ _j : Fin B, 2 * Real.exp (-(δ ^ 2) * μ / 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (uprob_or_le _ _).trans ?_
        have h1 := chernoff_upper (n := n) hB δ hδ0 hδ1 j
        have h2 := chernoff_lower (n := n) hB δ hδ0 hδ1 j
        linarith
    _ = 2 * B * Real.exp (-(δ ^ 2) * μ / 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OptBinsSol

end


-- ===== Solutions.OptBins.Cuckoo =====
section

namespace OptBinsSol

open Finset OptBins OblivCircuit

/-- deficiency Hall: if every set of balls `S` sees at least `|S| - s` bins, a Cuckoo
assignment with stash at most `s` exists -/
lemma validCuckoo_of_hall {n m s : ℕ} (u v : Fin n → Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s) :
    ValidCuckoo u v s := by
  classical
  let t : Fin n → Finset (Fin m ⊕ Fin s) := fun i =>
    insert (Sum.inl (u i)) (insert (Sum.inl (v i)) (univ.map Function.Embedding.inr))
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
    · subst hS; simp
    have hsub : ((S.image u ∪ S.image v).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr) ⊆ S.biUnion t := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, by simp [t]⟩
    have hdisj : Disjoint ((S.image u ∪ S.image v).map Function.Embedding.inl)
        (univ.map Function.Embedding.inr : Finset (Fin m ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        mem_univ, true_and] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hx'
      cases hc
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, card_univ,
      Fintype.card_fin] at this
    exact (h S).trans this
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => (f i).getLeft?, ?_, ?_, ?_⟩
  · intro i
    show (f i).getLeft? = none ∨ (f i).getLeft? = some (u i) ∨ (f i).getLeft? = some (v i)
    have := hft i
    simp only [t, mem_insert, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at this
    rcases this with h1 | h1 | ⟨c, h1⟩
    · right; left; rw [h1]; rfl
    · right; right; rw [h1]; rfl
    · left; rw [← h1]; rfl
  · intro i j hi hij
    simp only at hi hij
    apply hfinj
    cases hfi : f i with
    | inl b =>
      cases hfj : f j with
      | inl b' =>
        rw [hfi, hfj] at hij
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hij
        rw [hij]
      | inr c =>
        rw [hfi, hfj] at hij
        simp at hij
    | inr c =>
      rw [hfi] at hi
      simp at hi
  · have hsub : (univ.filter fun i => (f i).getLeft? = none).image f ⊆
        univ.map Function.Embedding.inr := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply]
      cases hfi : f i with
      | inl b => rw [hfi] at hi; simp at hi
      | inr c => exact ⟨c, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    convert this using 2

lemma exists_box_of_not_valid {n m s : ℕ} (u v : Fin n → Fin m) (h : ¬ ValidCuckoo u v s) :
    ∃ k ∈ Icc 1 n, ∃ K ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, u i ∈ K ∧ v i ∈ K := by
  classical
  have : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s :=
    fun hh => h (validCuckoo_of_hall u v hh)
  push Not at this
  obtain ⟨S, hS⟩ := this
  set K := S.image u ∪ S.image v with hKdef
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hSne
  have hK1 : 1 ≤ K.card :=
    Finset.card_pos.mpr ⟨u i0, mem_union_left _ (mem_image_of_mem u hi0)⟩
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := K.card + s + 1) (by omega)
  refine ⟨K.card, mem_Icc.mpr ⟨hK1, by omega⟩, K, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
    mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem u (hTS hi))
  · exact mem_union_right _ (mem_image_of_mem v (hTS hi))

lemma uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob; congr

lemma uprob_bex_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ x ∈ I, E x ω) ≤ ∑ x ∈ I, uprob (E x) := by
  rw [← Finset.sum_coe_sort I]
  refine le_trans (uprob_mono fun ω h => ?_) (uprob_exists_le (fun (x : I) => E x.1))
  obtain ⟨x, hx, h⟩ := h
  exact ⟨⟨x, hx⟩, h⟩

lemma box_count {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    ((univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K).card : ℝ) / (m : ℝ) ^ n
      = ((K.card : ℝ) / m) ^ T.card := by
  classical
  have h1 : (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) =
      Fintype.piFinset (fun i => if i ∈ T then K else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      have := hf i
      rwa [if_pos hi] at this
  rw [h1, Fintype.card_piFinset]
  push_cast
  rw [← Fin.prod_const n (m : ℝ), ← Finset.prod_div_distrib]
  have h2 : ∀ i : Fin n, ((if i ∈ T then K else univ).card : ℝ) / m =
      if i ∈ T then (K.card : ℝ) / m else 1 := by
    intro i
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    split_ifs
    · rfl
    · rw [card_univ, Fintype.card_fin, div_self hm']
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]

lemma box_prob {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      = ((K.card : ℝ) / m) ^ (2 * T.card) := by
  classical
  rw [uprob_eq]
  have hP : (univ.filter fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K) =
      (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) ×ˢ
        (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi; exact ⟨h1 i hi, h2 i hi⟩
  rw [hP, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm 2, pow_mul, ← box_count hm T K]
  ring

lemma q_le : Real.exp (5 / 2) / 16 ≤ 4 / 5 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (5 / 2)
  have he0 := Real.exp_pos 1
  have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
  nlinarith

lemma term_bound {n m s k : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 16 * (n : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hB : (n.choose (k + s + 1) : ℝ) ≤ (n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial :=
    Nat.choose_le_pow_div (k + s + 1) n
  have e1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hK0 k
  have e2 : (k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hK0 _
  have e3 : (k : ℝ) ^ (s + 1) ≤ (s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) (s + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hMpow : ((16 : ℝ) * n) ^ (k + 2 * (s + 1)) ≤ (m : ℝ) ^ (k + 2 * (s + 1)) :=
    pow_le_pow_left₀ (by positivity) hM _
  have hcm : (0 : ℝ) ≤ m.choose k := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ n.choose (k + s + 1) := Nat.cast_nonneg _
  calc (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((m : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * (k : ℝ) ^ (s + 1) * ((n : ℝ) ^ (k + s + 1) / (m : ℝ) ^ (k + 2 * (s + 1))) := by
        rw [div_pow, show 2 * (k + s + 1) = k + (k + s + 1) + (s + 1) by ring]
        have : (m : ℝ) ^ (k + (k + s + 1) + (s + 1)) = (m : ℝ) ^ k * (m : ℝ) ^ (k + 2 * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ Real.exp k * Real.exp k * ((s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2))
          * ((n : ℝ) ^ (k + s + 1) / ((16 : ℝ) * n) ^ (k + 2 * (s + 1))) := by
        gcongr
    _ = ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
        have hexp : Real.exp k * Real.exp k * Real.exp ((k : ℝ) / 2) = Real.exp (5 / 2) ^ k := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        rw [div_pow, show (k + s + 1) = k + (s + 1) by ring]
        field_simp
        rw [← hexp]
        ring

lemma sum_bound {n m s : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    ∑ k ∈ Icc 1 n, (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set C := ((s + 1).factorial : ℝ) * 2 ^ (s + 1) /
    ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1)) with hC
  set q := Real.exp (5 / 2) / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := q_le
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ k ∈ Icc 1 n, C * q ^ k := Finset.sum_le_sum fun k _ => term_bound hn hm
    _ = C * ∑ k ∈ Ico 1 (n + 1), q ^ k := by rw [← Finset.mul_sum]; rfl
    _ ≤ C * (q ^ 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 (by linarith)) hC0
    _ ≤ C * 4 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
        rw [hC, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 : (2 : ℝ) ^ (s + 1) * 32 ^ (s + 1) ≤ 16 ^ (s + 1) * 16 ^ (s + 1) := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hf : (0 : ℝ) ≤ (s + 1).factorial := Nat.cast_nonneg _
        have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (s + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h64 (mul_nonneg hf hn')]

theorem cuckoo_real (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  refine le_trans ?_ (sum_bound (s := s) hn hm)
  refine le_trans (uprob_mono fun uv h => exists_box_of_not_valid uv.1 uv.2 h) ?_
  refine le_trans (uprob_bex_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  refine le_trans (uprob_bex_le _ _) ?_
  have : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      ≤ (n.choose (k + s + 1) : ℝ) * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by
    intro K hK
    rw [mem_powersetCard] at hK
    refine le_trans (uprob_bex_le _ _) ?_
    rw [Finset.sum_congr rfl fun T hT => box_prob hm0 T K]
    rw [Finset.sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2, hK.2]]
    rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum this) ?_
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end OptBinsSol

end


-- ===== Solutions.OblivRAMLib.CuckooProb =====
section

/-! # OblivRAMLib.CuckooProb — probabilistic backbone of the oblivious Cuckoo table

* `uprob` algebra: invariance under equivalences, marginals, monotonicity, bridge to
  `PMF.uniformOfFintype`.
* `uprob_restrict`, `uprob_red`: a uniform random function evaluated at distinct points and
  reduced mod `2^j` (`j ≤ w`) is a uniform vector.
* `cuckoo_fail_le`: Cuckoo failure for `n ≤ n + k` balls is bounded by the `n + k` bound of
  `OptBins.cuckoo_stash` (proved in the bins bundle, `OptBinsSol.cuckoo_real`).
* `oracle_cuckoo_fail_le`: the same for bins `O(p0 kᵢ) mod 2^j`, `O(p1 kᵢ) mod 2^j` of a
  uniformly random oracle.
* `close_bind_of_eq_off`: coupling bound for `Close`.
-/

namespace OblivRAMLib

open OblivRAM OptBins
open OblivCircuit (uprob)

theorem uprob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    uprob (fun a => P (e a)) = uprob P := by
  classical
  unfold uprob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by simp) (by simp)
    (fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩)

theorem uprob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    uprob (fun x : α × β => P x.1) = uprob P := by
  classical
  unfold uprob
  have h1 : (Finset.univ.filter fun x : α × β => P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext x; simp
  rw [h1, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

theorem uprob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : β → Prop) :
    uprob (fun x : α × β => P x.2) = uprob P := by
  rw [← uprob_fst (β := α) P]
  exact uprob_equiv (Equiv.prodComm α β) (fun x : β × α => P x.1)

theorem uprob_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uprob P ≤ uprob Q := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha => by simp at ha ⊢; exact h a ha)

theorem uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; positivity

theorem uniform_prob_eq {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = uprob P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold uprob
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl

/-! ## Random functions at distinct points -/

theorem uprob_restrict {D X ι : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (p : ι → D) (hp : Function.Injective p) (P : (ι → X) → Prop) :
    uprob (fun O : D → X => P (fun i => O (p i))) = uprob P := by
  classical
  let q : D → Prop := fun d => d ∈ Finset.univ.image p
  let e : (D → X) ≃ ({d // q d} → X) × ({d // ¬ q d} → X) :=
    ((Equiv.sumCompl q).arrowCongr (Equiv.refl X)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : ι ≃ {d // q d} := Equiv.ofBijective (fun i => ⟨p i, Finset.mem_image_of_mem p
      (Finset.mem_univ i)⟩) ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  have key : ∀ O : D → X, (fun i => O (p i)) = fun i => (e O).1 (g i) := by
    intro O; funext i; rfl
  simp_rw [key]
  rw [uprob_equiv e (fun y => P (fun i => y.1 (g i)))]
  rw [uprob_fst (fun z : {d // q d} → X => P (fun i => z (g i)))]
  exact uprob_equiv ((g.symm).arrowCongr (Equiv.refl X)) P

/-- Reduction of a word mod `2^j`. -/
def red (w j : ℕ) (x : Word w) : Fin (2 ^ j) := ⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩

theorem uprob_red {w j : ℕ} (hj : j ≤ w) {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Fin (2 ^ j)) → Prop) :
    uprob (fun y : ι → Word w => P (fun i => red w j (y i))) = uprob P := by
  have hpow : 2 ^ (w - j) * 2 ^ j = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hj]
  let c : Fin (2 ^ (w - j)) × Fin (2 ^ j) ≃ Word w := finProdFinEquiv.trans (finCongr hpow)
  have hc : ∀ x, red w j (c x) = x.2 := by
    rintro ⟨a, b⟩
    apply Fin.ext
    simp only [red, c, Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  let e : (ι → Fin (2 ^ (w - j))) × (ι → Fin (2 ^ j)) ≃ (ι → Word w) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl ι) c)
  have he : ∀ z, (fun i => red w j (e z i)) = z.2 := by
    intro z; funext i; exact hc _
  rw [← uprob_equiv e]
  simp_rw [he]
  exact uprob_snd P

/-! ## Cuckoo failure -/

theorem validCuckoo_restrict {n k m s : ℕ} (u v : Fin (n + k) → Fin m)
    (h : ValidCuckoo u v s) :
    ValidCuckoo (fun i => u (Fin.castAdd k i)) (fun i => v (Fin.castAdd k i)) s := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun i => a (Fin.castAdd k i), fun i => h1 _, fun i j hi hij => ?_, ?_⟩
  · exact Fin.castAdd_injective _ _ (h2 _ _ hi hij)
  · refine le_trans ?_ h3
    refine Finset.card_le_card_of_injOn (Fin.castAdd k) (fun i hi => by simpa using hi) ?_
    intro i _ j _ hij; exact Fin.castAdd_injective _ _ hij

/-- Cuckoo failure for `n` balls is at most the `cuckoo_stash` bound for `n + k ≥ 1` balls. -/
theorem cuckoo_fail_le (n k m s : ℕ) (hn : 0 < n + k) (hm : 16 * (n + k) ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let e : (Fin (n + k) → Fin m) ≃ (Fin n → Fin m) × (Fin k → Fin m) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let E2 : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) ≃
      ((Fin n → Fin m) × (Fin n → Fin m)) × ((Fin k → Fin m) × (Fin k → Fin m)) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  have hE : ∀ y, (E2 y).1 = ((fun i => y.1 (Fin.castAdd k i)), (fun i => y.2 (Fin.castAdd k i))) := by
    intro y; rfl
  rw [← uprob_fst (β := (Fin k → Fin m) × (Fin k → Fin m))
    (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)]
  rw [← uprob_equiv E2]
  refine le_trans (uprob_mono (Q := fun y : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) =>
    ¬ ValidCuckoo y.1 y.2 s) ?_) (OptBinsSol.cuckoo_real (n + k) m s hn hm)
  intro y hy hv
  rw [hE] at hy
  exact hy (validCuckoo_restrict _ _ hv)

/-- Cuckoo failure for bins drawn from a uniformly random oracle at distinct points. -/
theorem oracle_cuckoo_fail_le {w j n k s : ℕ} (hj : j ≤ w) (hn : 0 < n + k)
    (hm : 16 * (n + k) ≤ 2 ^ j) (p0 p1 : Fin n → (Fin 3 → Word w))
    (hp : Function.Injective (Sum.elim p0 p1)) :
    uprob (fun O : Oracle w => ¬ ValidCuckoo (fun i => red w j (O (p0 i)))
        (fun i => red w j (O (p1 i))) s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  classical
  have h1 := uprob_restrict (X := Word w) (Sum.elim p0 p1) hp
    (fun y => ¬ ValidCuckoo (fun i => red w j (y (Sum.inl i))) (fun i => red w j (y (Sum.inr i))) s)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  rw [h1]
  have h2 := uprob_red (ι := Fin n ⊕ Fin n) hj
    (fun y => ¬ ValidCuckoo (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) s)
  simp only at h2
  rw [h2]
  rw [← uprob_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin (2 ^ j))).symm] at *
  exact le_trans (le_of_eq (by rfl)) (cuckoo_fail_le n k (2 ^ j) s hn hm)

/-! ## Coupling -/

theorem outer_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := (p.toOuterMeasure).mono (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]

theorem close_bind_of_eq_off {α β : Type*} [Fintype α] (μ : PMF α) (F H : α → PMF β)
    (B : Set α) (h : ∀ a, a ∉ B → F a = H a) :
    Close (μ.bind F) (μ.bind H) (μ.toOuterMeasure B).toReal := by
  classical
  intro E
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, tsum_fintype, tsum_fintype,
    PMF.toOuterMeasure_apply, tsum_fintype]
  have hfin : ∀ (G : α → PMF β) (a : α), μ a * (G a).toOuterMeasure E ≠ ⊤ := fun G a =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (outer_le_one _ _))
  rw [ENNReal.toReal_sum (fun a _ => hfin F a), ENNReal.toReal_sum (fun a _ => hfin H a),
    ENNReal.toReal_sum (fun a _ => by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top)]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  by_cases ha : a ∈ B
  · rw [Set.indicator_of_mem ha, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    have hx : ((F a).toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outer_le_one _ _)
    have hy : ((H a).toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outer_le_one _ _)
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := (F a).toOuterMeasure E),
      ENNReal.toReal_nonneg (a := (H a).toOuterMeasure E)]
  · rw [Set.indicator_of_notMem ha, h a ha]; simp

end OblivRAMLib

end


-- ===== Solutions.OblivRAMLib.Adaptive =====
section

/-! # OblivRAMLib.Adaptive — lazy sampling for adaptive distinct queries to a random function

A process queries a uniformly random function `O : D → X` adaptively; at each step it either
queries a point `q h = some d` (never queried before) or draws a fresh uniform value
(`q h = none`). The resulting history has the same law as when every step draws a fresh
uniform value (`adaptive_lazy`). Plus PMF algebra for uniform distributions.
-/

namespace OblivRAMLib

theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp

theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp

theorem bind_const_eq {α β : Type*} (μ : PMF α) (G : α → PMF β) (g : PMF β)
    (h : ∀ a, G a = g) : μ.bind G = g := by
  have : G = fun _ => g := funext h
  rw [this, PMF.bind_const]

/-- Splitting a uniform function at one point. -/
theorem uniform_fun_split {D X β : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    (d : D) (F : (D → X) → PMF β) :
    (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype X).bind fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x) := by
  classical
  let φ : X × (D → X) ≃ (D → X) × X :=
    { toFun := fun p => (Function.update p.2 d p.1, p.2 d)
      invFun := fun p => (p.1 d, Function.update p.1 d p.2)
      left_inv := by rintro ⟨x, O⟩; simp
      right_inv := by rintro ⟨O, y⟩; simp }
  have h1 : (PMF.uniformOfFintype X).bind (fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x)) =
      (PMF.uniformOfFintype (X × (D → X))).bind fun p => F (φ p).1 := by
    rw [uniform_prod, PMF.bind_bind]
    congr 1; funext x
    rw [PMF.bind_map]; rfl
  have h2 : (PMF.uniformOfFintype (X × (D → X))).bind (fun p => F (φ p).1) =
      (PMF.uniformOfFintype ((D → X) × X)).bind fun p => F p.1 := by
    rw [← uniform_map_equiv φ, PMF.bind_map]; rfl
  rw [h1, h2, uniform_prod, PMF.bind_bind]
  congr 1; funext O
  rw [PMF.bind_map]
  exact (bind_const_eq _ _ _ fun _ => rfl).symm

variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]

/-- Real process: query `O` at `q h`, or sample when `q h = none`. -/
noncomputable def realP (q : Hst → Option D) (nx : Hst → X → Hst) (O : D → X) :
    ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => match q h with
    | some d => realP q nx O T (nx h (O d))
    | none => (PMF.uniformOfFintype X).bind fun x => realP q nx O T (nx h x)

/-- Ideal process: always a fresh uniform value. -/
noncomputable def idealP (nx : Hst → X → Hst) : ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => (PMF.uniformOfFintype X).bind fun x => idealP nx T (nx h x)

theorem realP_update (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (O : D → X) (d : D) (x : X) :
    ∀ T h, d ∈ past h → realP q nx (Function.update O d x) T h = realP q nx O T h := by
  intro T
  induction T with
  | zero => intro h _; rfl
  | succ T ih =>
    intro h hd
    simp only [realP]
    cases hq : q h with
    | none =>
      simp only
      congr 1; funext y; exact ih _ (hpast h y hd)
    | some d' =>
      simp only
      have hne : d' ≠ d := fun he => hfresh h d' hq (he ▸ hd)
      rw [Function.update_of_ne hne]
      exact ih _ (hpast h _ hd)

/-- **Lazy sampling.** Adaptive distinct queries to a uniformly random function look like
fresh uniform samples. -/
theorem adaptive_lazy (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (hq : ∀ h d, q h = some d → ∀ x, d ∈ past (nx h x)) :
    ∀ T h, (PMF.uniformOfFintype (D → X)).bind (fun O => realP q nx O T h) = idealP nx T h := by
  intro T
  induction T with
  | zero => intro h; simp [realP, idealP]
  | succ T ih =>
    intro h
    cases hqh : q h with
    | none =>
      simp only [realP, idealP, hqh]
      rw [PMF.bind_comm]
      congr 1; funext x; exact ih _
    | some d =>
      simp only [realP, idealP, hqh]
      rw [uniform_fun_split d]
      congr 1; funext x
      simp only [Function.update_self]
      rw [← ih (nx h x)]
      congr 1; funext O
      exact realP_update q nx past hfresh hpast O d x T _ (hq h d hqh x)

end OblivRAMLib

end


-- ===== Solutions.OblivRAMLib.TwoChoice =====
section

/-! # OblivRAMLib.TwoChoice — security of a two-choice hash table from a functional spec

`Spec` says, for a machine `M`:
* **Build** on the shuffled input `I ∘ π` is deterministic with the fixed trace `tb`, whenever
  the "good" event `Good O I` holds (for Cuckoo hashing: a Cuckoo assignment with the stash
  size exists for the bins `O(k,0,0) mod 2^j`, `O(k,1,0) mod 2^j` of the real keys);
* **Lookup k** has trace `LT (hsh j O k)` (a function of the two bins of `k` only), the
  functionality's answer, and removes `k`; **Lookup ⊥** has trace `LT b` for a uniform pair `b`;
* **Extract** has the fixed trace `te` and outputs the current array.
Then the table is `Pr[¬ Good]`-secure (`secure_of_spec`): on `Good` the real experiment
equals a hybrid whose lookup traces are the oracle's bins at fresh keys, which by lazy
sampling (`Adaptive.adaptive_lazy`) are i.i.d. uniform pairs. -/

namespace OblivRAMLib.TwoChoice

open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)

variable {w n K : ℕ}

def hp0 (k : Word w) : Fin 3 → Word w := ![k, Word.zero w, Word.zero w]
def hp1 (k : Word w) : Fin 3 → Word w := ![k, Word.ofNat w 1, Word.zero w]

/-- The two bins of key `k`. -/
def hsh (j : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  (red w j (O (hp0 k)), red w j (O (hp1 k)))

structure Spec (M : Machine w K) (fuel j : ℕ)
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (tb te : Trace)
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ r m, M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
      PMF.pure (some (r, m, tb)) ∧ Rep O (I ∘ π) r m
  lookup : ∀ (O : Oracle w) X r m (k : Word w), Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r (lookupCmd (some k))) m = PMF.pure (some (r', m', LT (hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X

/-! ## Functionality lemmas -/

theorem unvisited_comp_snoc (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (q : Option (Word w)) :
    unvisited (unvisited I Q ∘ π) [q] = unvisited I (Q ++ [q]) ∘ π := by
  funext i
  apply Option.ext
  rintro ⟨k, v⟩
  simp only [Option.mem_def, Function.comp, unvisited_some, List.mem_append, not_or]
  tauto

theorem idealAnswer_unv (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (k : Word w) (hk : some k ∉ Q) :
    idealAnswer (unvisited I Q ∘ π) (some k) = idealAnswer I (some k) := by
  classical
  have hiff : (∃ i v, (unvisited I Q ∘ π) i = some (k, v)) ↔ ∃ i v, I i = some (k, v) := by
    constructor
    · rintro ⟨i, v, hi⟩
      simp only [Function.comp, unvisited_some] at hi
      exact ⟨π i, v, hi.1⟩
    · rintro ⟨i, v, hi⟩
      refine ⟨π.symm i, v, ?_⟩
      simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
      exact ⟨hi, hk⟩
  simp only [idealAnswer]
  by_cases h : ∃ i v, I i = some (k, v)
  · rw [dif_pos (hiff.mpr h), dif_pos h]
    have h1 := (unvisited_some I Q _ _ _).mp
      (Classical.choose_spec (Classical.choose_spec (hiff.mpr h)))
    have h2 := Classical.choose_spec (Classical.choose_spec h)
    have he := hI _ _ _ _ _ h1.1 h2
    have e4 := h1.1.symm.trans ((congrArg I he).trans h2)
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at e4
    rw [e4]
  · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h]

/-! ## The hybrid -/

section hybrid

variable (M : Machine w K) (fuel j : ℕ) (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
  (a : OblivHT.Adversary w n)

/-- Next lookup history given the pair of bins revealed. -/
noncomputable def nx (h : LHist w) (x : Fin (2 ^ j) × Fin (2 ^ j)) : LHist w :=
  h ++ [(idealAnswer a.input (a.next h), LT x)]

/-- Final outcome of the hybrid. -/
noncomputable def G (π : Equiv.Perm (Fin n)) (h : LHist w) : Option (Outcome w n) :=
  some (tb, h, unvisited a.input (queried a h) ∘ π, te)

/-- Continuation after the lookups in `realWith`. -/
noncomputable def kont (O : Oracle w) : Option (Regs w K × Mem w × LHist w) →
    PMF (Option (Outcome w n))
  | none => PMF.pure none
  | some (r2, m2, h) => (M.run O fuel (setIn r2 extractCmd) m2).map fun
      | none => none
      | some (_, m3, te) => some (tb, h, readArr n m3, te)

variable {M fuel j tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}

theorem lookups_eq (S : Spec M fuel j Rep Good tb te LT) (ha : Valid a) (O : Oracle w)
    (π : Equiv.Perm (Fin n)) :
    ∀ T (h : LHist w) r m, Rep O (unvisited a.input (queried a h) ∘ π) r m →
      (realLookups M fuel O a T r m h).bind (kont M fuel tb O) =
        (OblivRAMLib.realP a.next (nx j LT a) (hsh j O) T h).map (G tb te a π) := by
  intro T
  induction T with
  | zero =>
    intro h r m hR
    obtain ⟨r', m', hrun, hread⟩ := S.extract O _ r m hR
    simp only [realLookups, PMF.pure_bind, kont, hrun, OblivRAMLib.realP, PMF.pure_map]
    rw [hread]; rfl
  | succ T ih =>
    intro h r m hR
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    cases hq : a.next h with
    | some k =>
      obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O _ r m k hR
      rw [idealAnswer_unv _ ha.1 _ _ _ (hkq k hq), unvisited_comp_snoc] at *
      have hR2 : Rep O (unvisited a.input (queried a (nx j LT a h (hsh j O k))) ∘ π) r' m' := by
        unfold nx; rw [queried_snoc, hq]; exact hR'
      simp only [realLookups, hq, hrun, PMF.pure_bind, OblivRAMLib.realP]
      rw [← ih _ r' m' hR2]
      unfold nx; rw [hans, hq]
    | none =>
      obtain ⟨f, hrun, hf⟩ := S.lookupNone O _ r m hR
      simp only [realLookups, hq, hrun, OblivRAMLib.realP, PMF.bind_map, PMF.map_bind,
        PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      simp only [Function.comp, PMF.pure_bind]
      have hR2 : Rep O (unvisited a.input (queried a (nx j LT a h b)) ∘ π) (f b).1 (f b).2 := by
        unfold nx; rw [queried_snoc, hq, ← unvisited_comp_snoc]
        have := (hf b).2
        rwa [show unvisited (unvisited a.input (queried a h) ∘ π) [none] =
          unvisited a.input (queried a h) ∘ π from by
            rw [unvisited_comp_snoc]; funext i; simp only [Function.comp]
            unfold unvisited; rcases a.input (π i) with _ | ⟨k, v⟩ <;> simp] at *
      rw [← ih _ _ _ hR2]
      unfold nx; rw [(hf b).1, hq]; rfl

theorem realWith_eq (S : Spec M fuel j Rep Good tb te LT) (ha : Valid a) (O : Oracle w)
    (hG : Good O a.input) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWith M fuel O a T π = (OblivRAMLib.realP a.next (nx j LT a) (hsh j O) T []).map (G tb te a π) := by
  obtain ⟨r, m, hrun, hR⟩ := S.build O a.input π ha.1 hG
  have hR' : Rep O (unvisited a.input (queried a []) ∘ π) r m := by
    have hq : queried a [] = [] := rfl
    rw [hq, unvisited_nil]; exact hR
  rw [← lookups_eq S ha O π T [] r m hR']
  simp only [realWith, hrun, PMF.pure_bind]
  rfl

end hybrid

/-! ## The ideal side -/

/-- `T` independent uniform values. -/
noncomputable def seqS (X : Type*) [Fintype X] [Nonempty X] : ℕ → PMF (List X)
  | 0 => PMF.pure []
  | T + 1 => (PMF.uniformOfFintype X).bind fun x => (seqS X T).map (x :: ·)

theorem seqS_length {X : Type*} [Fintype X] [Nonempty X] :
    ∀ T, ∀ l ∈ (seqS X T).support, l.length = T := by
  intro T
  induction T with
  | zero => intro l hl; simp [seqS] at hl; simp [hl]
  | succ T ih =>
    intro l hl
    simp only [seqS, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hl
    obtain ⟨x, -, l', hl', rfl⟩ := hl
    simp [ih l' hl']

theorem bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp

section ideal

variable {j : ℕ} (te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)

theorem idealP_eq : ∀ T (h : LHist w),
    OblivRAMLib.idealP (nx j LT a) T h = (seqS _ T).map (fun l =>
      idealLookups a (fun i => (l.map LT ++ [te]).getD (i - h.length - 1) []) T h) := by
  intro T
  induction T with
  | zero => intro h; simp [OblivRAMLib.idealP, seqS, idealLookups, PMF.pure_map]
  | succ T ih =>
    intro h
    simp only [OblivRAMLib.idealP, seqS, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [ih]
    refine congrArg (fun f => PMF.map f _) (funext fun l => ?_)
    simp only [Function.comp, idealLookups]
    have e1 : (List.map LT (x :: l) ++ [te]).getD (h.length + 1 - h.length - 1) [] = LT x := by
      simp
    rw [e1]
    apply idealLookups_congr
    intro i hi _
    simp only [nx, List.length_append, List.length_singleton] at hi ⊢
    have : i - h.length - 1 = (i - (h.length + 1) - 1) + 1 := by omega
    rw [this, List.map_cons, List.cons_append, List.getD_cons_succ]

end ideal

/-! ## Main theorem -/

theorem hsh_uniform {j : ℕ} (hw : 1 ≤ w) (hj : j ≤ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hsh j) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hsh j O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hsh j ⁻¹' E)).toReal =
      uprob (fun O => hsh j O ∈ E) := h1
  rw [h1', h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hinj : Function.Injective (Sum.elim hp0 hp1 : Word w ⊕ Word w → (Fin 3 → Word w)) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [this]
  have k1 := uprob_restrict (X := Word w) _ hinj
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hsh j O ∈ E) = uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp

variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}

/-- The simulator: fixed build trace, `T` lookup traces of i.i.d. uniform bin pairs, fixed
extract trace. -/
noncomputable def Sim (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (T : ℕ) :
    PMF (List Trace) :=
  (seqS _ T).map fun l => tb :: (l.map LT ++ [te])

theorem secure_of_spec (hw : 1 ≤ w) (hj : j ≤ w) (S : Spec M fuel j Rep Good tb te LT) (ε : ℝ)
    (hε : ∀ I : Fin n → Elem w, DistinctKeys I →
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ Good O I}).toReal ≤ ε) :
    HTSecure n M fuel ε := by
  refine ⟨Sim tb te LT, fun a T ha => ?_⟩
  let H : Oracle w → PMF (Option (Outcome w n)) := fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
      (OblivRAMLib.realP a.next (nx j LT a) (hsh j O) T []).map (G tb te a π)
  have hclose : Close (realExp M fuel a T) ((PMF.uniformOfFintype (Oracle w)).bind H) ε := by
    refine close_mono (close_bind_of_eq_off _ _ H {O | ¬ Good O a.input} ?_) (hε _ ha.1)
    intro O hO
    simp only [Set.mem_ofPred_eq, not_not] at hO
    exact congrArg (PMF.bind _) (funext fun π => realWith_eq S ha O hO T π)
  have hideal : (PMF.uniformOfFintype (Oracle w)).bind H = OblivHT.idealExp (Sim tb te LT) a T := by
    simp only [H]
    rw [PMF.bind_comm]
    have hlazy : (PMF.uniformOfFintype (Oracle w)).bind
        (fun O => OblivRAMLib.realP a.next (nx j LT a) (hsh j O) T []) =
        OblivRAMLib.idealP (nx j LT a) T [] := by
      have := adaptive_lazy (D := Word w) (X := Fin (2 ^ j) × Fin (2 ^ j)) a.next (nx j LT a)
        (fun h => {k | some k ∈ queried a h})
        (fun h k hk => ha.2 h k hk)
        (fun h x k hk => by
          simp only [Set.mem_ofPred_eq, nx, queried_snoc, List.mem_append] at hk ⊢; exact Or.inl hk)
        (fun h k hk x => by simp [nx, queried_snoc, hk]) T []
      rw [← this, ← hsh_uniform hw hj, PMF.bind_map]; rfl
    have step : ∀ π : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Oracle w)).bind
        (fun O => (OblivRAMLib.realP a.next (nx j LT a) (hsh j O) T []).map (G tb te a π)) =
        (OblivRAMLib.idealP (nx j LT a) T []).map (G tb te a π) := by
      intro π; rw [← hlazy, PMF.map_bind]
    have lhs : ∀ (p : PMF (Equiv.Perm (Fin n))) (q : PMF (List (Fin (2 ^ j) × Fin (2 ^ j))))
        (F : Equiv.Perm (Fin n) → List (Fin (2 ^ j) × Fin (2 ^ j)) → Option (Outcome w n)),
        p.bind (fun π => q.map (F π)) = q.bind (fun l => p.map (fun π => F π l)) := by
      intro p q F; simp only [← PMF.bind_pure_comp]; rw [PMF.bind_comm]; rfl
    simp only [step, idealP_eq te LT a T [], List.length_nil, PMF.map_comp]
    rw [lhs]
    simp only [OblivHT.idealExp, Sim, PMF.bind_map]
    apply bind_congr_support
    intro l hl
    have hlen := seqS_length T l hl
    simp only [Function.comp_apply]
    have hco : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a :
        PMF (Fin n → Fin n)) = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (⇑) := rfl
    rw [hco, PMF.map_comp]
    refine congrArg (fun F => PMF.map F _) (funext fun σ => ?_)
    have hS : idealLookups a (fun i => (tb :: (l.map LT ++ [te])).getD i []) T [] =
        idealLookups a (fun i => (l.map LT ++ [te]).getD (i - 0 - 1) []) T [] := by
      apply idealLookups_congr
      intro i hi _
      simp only [List.length_nil] at hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    have hte : (tb :: (l.map LT ++ [te])).getD (T + 1) [] = te := by
      rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp [hlen])]
      simp [hlen]
    simp only [G, Function.comp_apply, hS, hte, List.getD_cons_zero]
  rw [← hideal]; exact hclose

end OblivRAMLib.TwoChoice

end


-- ===== Solutions.OblivRAMLib.CuckooHT =====
section

/-! # OblivRAMLib.CuckooHT — `OptHT.cuckoo_ht` from a Cuckoo-table implementation

`GoodC j s O I`: the real elements of `I` admit a Cuckoo assignment into the `2^j` bins
`hsh j O k` with at most `s` stashed. `goodC_bound`: `Pr_O[¬ GoodC] ≤ 4 (s+1)! / (32 n)^(s+1)`
(from `OptBins.cuckoo_stash`). `cuckoo_ht_of_impl`: the exact conclusion of `OptHT.cuckoo_ht`
from `CuckooImpl` (a machine meeting `TwoChoice.Spec` with `Good = GoodC` and the cost bounds). -/

namespace OblivRAMLib.CuckooHT

open OblivRAM OblivHT OblivRAMLib.TwoChoice OptBins
open OblivCircuit (uprob)

variable {w n : ℕ}

def keyOf : Elem w → Word w
  | some (k, _) => k
  | none => Word.zero w

/-- A Cuckoo assignment of the real elements of `I`, at most `s` of them stashed. -/
def GoodC (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) →
      asg i = none ∨ asg i = some (hsh j O k).1 ∨ asg i = some (hsh j O k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s

theorem goodC_bound (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (hn : 0 < n) (hm : 16 * n ≤ 2 ^ j)
    (I : Fin n → Elem w) (hI : DistinctKeys I) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  have hu := uniform_prob_eq (α := Oracle w) (fun O => ¬ GoodC j s O I)
  rw [hu]
  set R := Finset.univ.filter fun i => I i ≠ none with hR
  set n' := R.card
  let e : Fin n' ≃ R := R.equivFin.symm
  let kt : Fin n' → Word w := fun t => keyOf (I (e t))
  have hreal : ∀ t, ∃ v, I (e t) = some (kt t, v) := by
    intro t
    have := (Finset.mem_filter.mp (e t).2).2
    rcases h : I (e t) with _ | ⟨k, v⟩
    · exact absurd h this
    · exact ⟨v, by simp [kt, h, keyOf]⟩
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hkt : Function.Injective kt := by
    intro t t' h
    obtain ⟨v, hv⟩ := hreal t
    obtain ⟨v', hv'⟩ := hreal t'
    rw [h] at hv
    exact e.injective (Subtype.ext (hI _ _ _ _ _ hv hv'))
  have hinj : Function.Injective (Sum.elim (fun t => hp0 (kt t)) (fun t => hp1 (kt t))) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [hkt this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [hkt this]
  have hnn : n' ≤ n := by
    calc n' ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hb := oracle_cuckoo_fail_le (s := s) (k := n - n') hj (by omega)
    (by rw [Nat.add_sub_cancel' hnn]; exact hm) _ _ hinj
  rw [Nat.add_sub_cancel' hnn] at hb
  refine le_trans (uprob_mono ?_) hb
  intro O hG hV
  apply hG
  obtain ⟨a, h1, h2, h3⟩ := hV
  refine ⟨fun i => if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) else none, ?_, ?_, ?_⟩
  · intro i k v hi
    have hne : I i ≠ none := by rw [hi]; simp
    simp only [dif_pos hne]
    set t := e.symm ⟨i, _⟩
    have het : (e t : Fin n) = i := by simp [t]
    have hk : kt t = k := by simp only [kt, het, hi, keyOf]
    rcases h1 t with h | h | h
    · exact Or.inl h
    · right; left; rw [h]; simp [hsh, hk]
    · right; right; rw [h]; simp [hsh, hk]
  · intro i i' hne heq
    have hi : I i ≠ none := by intro h; apply hne; simp [h]
    have hi' : I i' ≠ none := by intro h; rw [heq] at hne; apply hne; simp [h]
    simp only [dif_pos hi, dif_pos hi'] at hne heq
    have := h2 _ _ hne heq
    have := congrArg (fun t => (e t : Fin n)) this
    simpa using this
  · refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n' with h0 | hpos
    · have hRe : R = ∅ := Finset.card_eq_zero.mp h0
      have : (Finset.univ.filter fun i => I i ≠ none ∧
          (if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            else none) = none) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hne
        have : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hRe] at this; simp at this
      rw [this]; simp
    refine Finset.card_le_card_of_injOn
      (fun i => if h : I i ≠ none then e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else ⟨0, hpos⟩) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨hne, hnone⟩ := hi
      simp only [dif_pos hne] at hnone
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hne]
      exact hnone
    · intro i hi i' hi' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
      simp only [dif_pos hi.1, dif_pos hi'.1] at heq
      have := congrArg (fun t => (e t : Fin n)) heq
      simpa using this

/-- The remaining implementation gap: a Cuckoo-table machine. -/
def CuckooImpl (w n s : ℕ) : Prop :=
  ∃ (j : ℕ) (M : Machine w 1021) (fuel : ℕ) (tb te : Trace)
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
    (Rep : Oracle w → (Fin n → Elem w) → Regs w 1021 → Mem w → Prop),
    j ≤ w ∧ 16 * n ≤ 2 ^ j ∧ Spec M fuel j Rep (GoodC j s) tb te LT ∧
    HTCost n M fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1) ^ 2) (2 ^ 1100 * (s + 1))
      (2 ^ 1100 * n * (Nat.clog 2 n + 1))

/-- `OptHT.cuckoo_ht`, conclusion verbatim, from an implementation. -/
theorem cuckoo_ht_of_impl (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (himpl : CuckooImpl w n s) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1) ^ 2) (2 ^ 1100 * (s + 1))
        (2 ^ 1100 * n * (Nat.clog 2 n + 1)) ∧
      HTSecure n M fuel (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  obtain ⟨j, M, fuel, tb, te, LT, Rep, hj, hm, S, hcost⟩ := himpl
  exact ⟨M, fuel, hcost, secure_of_spec hw hj S _
    (fun I hI => goodC_bound hw hj (by omega) hm I hI)⟩

end OblivRAMLib.CuckooHT

end


-- ===== Solutions.OblivRAMLib.CkGood =====
section

/-! # OblivRAMLib.CkGood — `GoodC` gives the deficiency bound used by the peeling analysis -/

set_option autoImplicit false

namespace OblivRAMLib.CkGood

open OblivRAM OblivHT OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT OblivRAMLib.CkPeel

variable {w n : ℕ}

/-- Bins of element `i` (from its key; dummies use the key `0`). -/
def bOf (j : ℕ) (O : Oracle w) (X : Fin n → Elem w) (i : Fin n) (t : Fin 2) : ℕ :=
  if t = 0 then (hsh j O (keyOf (X i))).1.val else (hsh j O (keyOf (X i))).2.val

theorem goodC_perm (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n))
    (h : GoodC j s O I) : GoodC j s O (I ∘ π) := by
  classical
  obtain ⟨asg, h1, h2, h3⟩ := h
  refine ⟨asg ∘ π, fun i k v hi => h1 (π i) k v hi, fun i i' hne he => π.injective (h2 _ _ hne he),
    le_trans (le_of_eq ?_) h3⟩
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi; simpa using hi
  · intro i _ i' _ h; exact π.injective h
  · intro i hi; exact ⟨π.symm i, by simpa using hi, by simp⟩

theorem goodC_defic (j s : ℕ) (O : Oracle w) (X : Fin n → Elem w) (hG : GoodC j s O X) :
    ∀ F : Finset (Fin n), (∀ i ∈ F, X i ≠ none) →
      F.card ≤ (binsOf (bOf j O X) F).card + s := by
  classical
  obtain ⟨asg, h1, h2, h3⟩ := hG
  intro F hF
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun i => asg i ≠ none)
  have hU : (F.filter fun i => ¬ asg i ≠ none).card ≤ s := by
    refine le_trans (Finset.card_le_card ?_) h3
    intro i hi
    simp only [Finset.mem_filter, not_not] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hF i hi.1, hi.2⟩
  have hA : (F.filter fun i => asg i ≠ none).card ≤ (binsOf (bOf j O X) F).card := by
    refine Finset.card_le_card_of_injOn (fun i => ((asg i).getD 0).val) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi
      obtain ⟨hiF, hne⟩ := hi
      obtain ⟨⟨k, v⟩, hx⟩ := Option.ne_none_iff_exists'.mp (hF i hiF)
      simp only [binsOf, Finset.coe_biUnion, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      refine ⟨i, hiF, ?_⟩
      rcases h1 i k v hx with h | h | h
      · exact absurd h hne
      · left; simp [h, bOf, hx, keyOf]
      · right; simp [h, bOf, hx, keyOf]
    · intro i hi i' hi' he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hi'
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi.2
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp hi'.2
      simp only [ha, ha', Option.getD_some] at he
      have : a = a' := Fin.ext he
      exact h2 i i' hi.2 (by rw [ha, ha', this])
  omega

end OblivRAMLib.CkGood

end


-- ===== Solutions.OblivRAMLib2.ScanHT2 =====
section

/-! # Full-scan hash table: exact (error 0), Build/Extract free, Lookup `4n` accesses.

Registers: `0,1,2` command / answer, `3` phase, `4` element index, `5,6,7` flag/key/value read,
`8` found flag, `9` answer value. Every Lookup reads the three cells of every element and
rewrites the flag cell, zeroing the flag of the element whose key matches. Halting states are
marked by register `2 = 2`, which no command has. -/

namespace OblivRAMLib2.ScanHT2

open OblivRAM OblivHT OblivRAMLib

variable {w : ℕ}

abbrev Rg (w : ℕ) := Regs w 960

def iP : Fin (960 + 3) := 3
def iI : Fin (960 + 3) := 4
def iV0 : Fin (960 + 3) := 5
def iV1 : Fin (960 + 3) := 6
def iV2 : Fin (960 + 3) := 7
def iF : Fin (960 + 3) := 8
def iA : Fin (960 + 3) := 9

def one (w : ℕ) : Word w := Word.ofNat w 1
def two (w : ℕ) : Word w := Word.ofNat w 2

/-- Match test on the cells just read. -/
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w

instance (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance

def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)

def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)

def rd (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)

def scanHT (w n : ℕ) : Machine w 960 where
  step r :=
    if r 2 = two w then .halt
    else if r 0 = one w then
      if (r iP).val = 0 then
        if (r iI).val < n then .read (3 * (r iI).val) (rd r iV0 1)
        else .sample 1 Nat.one_pos (fun _ => finL r)
      else if (r iP).val = 1 then .read (3 * (r iI).val + 1) (rd r iV1 2)
      else if (r iP).val = 2 then .read (3 * (r iI).val + 2) (rd r iV2 3)
      else .write (3 * (r iI).val) (if mt r then Word.zero w else r iV0) (afterW r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w))

def elemTrace (i : ℕ) : Trace := [(false, 3 * i), (false, 3 * i + 1), (false, 3 * i + 2), (true, 3 * i)]

def scanTr (n : ℕ) : Trace := (List.range n).flatMap elemTrace

theorem scanTr_length (n : ℕ) : (scanTr n).length = 4 * n := by
  unfold scanTr
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, elemTrace] at ih ⊢; omega

/-! ### Words -/

theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this

theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]


section words
variable (hw : 2 ≤ w)
include hw

theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)

theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_zero' : two w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_one : two w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)

theorem lookupCmd_2_ne_two (kq : Option (Word w)) : lookupCmd kq 2 ≠ two w := by
  cases kq with
  | none => simp only [lookupCmd]; exact fun h => two_ne_zero' hw (by simpa using h.symm)
  | some k => simp only [lookupCmd]; exact fun h => two_ne_one hw (by simpa [one] using h.symm)

theorem lookupCmd_0 (kq : Option (Word w)) : lookupCmd kq 0 = one w := by
  cases kq <;> simp [lookupCmd, one]

/-- The machine's match test on `(flag(U i), key(X i))` is the predicate `M`. -/
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]

end words

/-! ### The lookup loop -/

/-- Element `i` matches the lookup `kq` in the current table `U`. -/
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)

/-- The table after the lookup: matching elements become dummies. -/
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i

def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2

def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i

/-- One loop iteration on (registers, memory), following the machine. -/
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))

def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)


theorem low_ne {i : Fin (960 + 3)} (hi : i.val < 3) (j : Fin (960 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega

@[simp] theorem rd_low (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]

@[simp] theorem afterW_low (r : Rg w) (x : Fin (960 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]

section loop

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn

theorem setIn_low' (i : Fin (960 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]

theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (960 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    -- the three reads
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]

end loop

/-! ### Machine steps -/

section steps
variable {n : ℕ} (r : Rg w)

theorem step_halt (h2 : r 2 = two w) : (scanHT w n).step r = .halt := by simp [scanHT, h2]

theorem step_other (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w)) := by
  simp [scanHT, h2, h0]

variable (h2 : r 2 ≠ two w) (h0 : r 0 = one w)
include h2 h0

theorem step_r0 (hP : (r iP).val = 0) (hlt : (r iI).val < n) :
    (scanHT w n).step r = .read (3 * (r iI).val) (rd r iV0 1) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_pos hlt]

theorem step_fin (hP : (r iP).val = 0) (hlt : ¬ (r iI).val < n) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => finL r) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_neg hlt]

theorem step_r1 (hP : (r iP).val = 1) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 1) (rd r iV1 2) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_pos hP, hI]

theorem step_r2 (hP : (r iP).val = 2) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 2) (rd r iV2 3) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_pos hP, hI]

theorem step_w (hP : (r iP).val = 3) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .write (3 * i) (if mt r then Word.zero w else r iV0) (afterW r) := by
  simp only [scanHT]
  rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), hI]

end steps

@[simp] theorem rd_P (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
theorem rd_I (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (hi : i ≠ iI) :
    rd r i p v iI = r iI := by
  simp only [rd]; rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_of_ne hi.symm]

section lookup

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn

theorem body_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < n)
    (h2 : p.1 2 ≠ two w) (h0 : p.1 0 = one w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanHT w n) O p.1 p.2 (body p).1 (body p).2 (elemTrace j) 4 := by
  set i := (p.1 iI).val with hi
  set r1 := rd p.1 iV0 1 (p.2 (3 * i))
  set r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  set r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  have hPv : (p.1 iP).val = 0 := by rw [hP]; rfl
  have s1 := step_r0 p.1 h2 h0 (n := n) hPv (by omega)
  have l1 : ∀ x : Fin (960 + 3), x.val < 3 → r1 x = p.1 x := fun x hx => rd_low _ _ _ _ x hx (by simp [iV0])
  have l2 : ∀ x : Fin (960 + 3), x.val < 3 → r2 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV1])).trans (l1 x hx)
  have l3 : ∀ x : Fin (960 + 3), x.val < 3 → r3 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV2])).trans (l2 x hx)
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have s2 := step_r1 r1 (by rw [l1 2 (by decide)]; exact h2) (by rw [l1 0 (by decide)]; exact h0)
    (n := n) (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]) i I1
  have s3 := step_r2 r2 (by rw [l2 2 (by decide)]; exact h2) (by rw [l2 0 (by decide)]; exact h0)
    (n := n) (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]) i I2
  have s4 := step_w r3 (by rw [l3 2 (by decide)]; exact h2) (by rw [l3 0 (by decide)]; exact h0)
    (n := n) (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]) i I3
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [elemTrace]; omega) rfl

theorem lookup_run (O : Oracle w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
    (X U : Fin n → Elem w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hm : MemInv X U m) (hs : Sub U X) :
    ∃ r' m', (scanHT w n).run O (4 * n + 2) (setIn r (lookupCmd kq)) m =
        PMF.pure (some (r', m', scanTr n)) ∧
      r' iP = Word.zero w ∧ r' iI = Word.zero w ∧ r' iF = Word.zero w ∧
      MemInv X (U' kq U) m' ∧
      (answer r' = none ↔ ¬ ∃ i, Mt kq U i) ∧
      (∀ a, answer r' = some a → ∃ i k, kq = some k ∧ U i = some (k, a)) := by
  have hinv := inv hw hn kq r m X U hP hI hF hm hs
  set rs := setIn r (lookupCmd kq)
  have hrs2 : rs 2 ≠ two w := by
    simp only [rs]; rw [setIn_low' hw hn kq r 2 (by decide)]; exact lookupCmd_2_ne_two hw kq
  have hrs0 : rs 0 = one w := by simp only [rs]; rw [setIn_low' hw hn kq r 0 (by decide)]; exact lookupCmd_0 hw kq
  have hloop := DetExec.iter (M := scanHT w n) (O := O) (fun j => (st (rs, m) j).1)
    (fun j => (st (rs, m) j).2) elemTrace 4 n (fun j hj => by
      obtain ⟨h0, hP', hI', -⟩ := hinv j hj.le
      exact body_exec hw hn O (st (rs, m) j) j hj (by rw [h0 2 (by decide)]; exact hrs2)
        (by rw [h0 0 (by decide)]; exact hrs0) hP' (by rw [hI']; exact ofNat_val (by omega)))
  obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := hinv n le_rfl
  set pn := st (rs, m) n
  have hfin := step_fin (n := n) pn.1 (by rw [h0 2 (by decide)]; exact hrs2)
    (by rw [h0 0 (by decide)]; exact hrs0) (by rw [hP']; rfl)
    (by rw [hI', ofNat_val hn]; exact lt_irrefl n)
  have hhalt : (scanHT w n).step (finL pn.1) = .halt := step_halt _ (by simp [finL, iP, iI, iF])
  have hex := (hloop.trans (DetExec.skip hfin (DetExec.refl _ _)))
  refine ⟨finL pn.1, pn.2, hex.run_eq hhalt _ (by omega) |>.trans (by simp [scanTr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmf i, if_pos i.isLt]
    · rw [hmo _ (by omega)]; exact (hm i).2.1
    · rw [hmo _ (by omega)]; exact (hm i).2.2
  · have hans : answer (finL pn.1) = if pn.1 iF = one w then some (pn.1 iA) else none := by
      unfold answer
      have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
        simp [finL, iP, iI, iF]
      have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
      rw [e0, e1]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd h2.symm (one_ne_zero' hw)
      · rfl
    rw [hans]
    by_cases h : pn.1 iF = one w
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_not]
      obtain ⟨i, -, hi⟩ := hFiff.mp h; exact ⟨i, hi⟩
    · rw [if_neg h]; simp only [true_iff]
      rintro ⟨i, hi⟩; exact h (hFiff.mpr ⟨i, i.isLt, hi⟩)
  · intro a ha
    have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
      simp [finL, iP, iI, iF]
    have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
    unfold answer at ha
    rw [e0, e1] at ha
    by_cases h : pn.1 iF = one w
    · rw [if_pos h] at ha
      have hone : one w = Word.ofNat w 1 := rfl
      rw [if_pos hone] at ha
      obtain ⟨i, -, k, hk, hU⟩ := hFA h
      exact ⟨i, k, hk, (Option.some.inj ha) ▸ hU⟩
    · rw [if_neg h, if_neg (fun h' => one_ne_zero' hw h'.symm)] at ha
      cases ha

end lookup

/-! ### Functionality lemmas -/

section func
variable {n : ℕ}

theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩

theorem unvisited_none_or (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) :
    unvisited I Q i = none ∨ unvisited I Q i = I i := by
  classical
  unfold unvisited
  rcases I i with _ | ⟨k', v'⟩
  · simp
  · simp only; split_ifs <;> simp

theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp

theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp

theorem U'_unvisited (I : Fin n → Elem w) (Q : List (Option (Word w))) (π : Equiv.Perm (Fin n))
    (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q) :
    U' kq (unvisited I Q ∘ π) = unvisited I (Q ++ [kq]) ∘ π := by
  classical
  funext i
  simp only [U', Function.comp]
  have hM : Mt kq (unvisited I Q ∘ π) i ↔ ∃ k v, kq = some k ∧ I (π i) = some (k, v) := by
    unfold Mt; simp only [Function.comp, unvisited_some]
    constructor
    · rintro ⟨k, v, hk, h, -⟩; exact ⟨k, v, hk, h⟩
    · rintro ⟨k, v, hk, h⟩; exact ⟨k, v, hk, h, hkq k hk⟩
  by_cases hm : Mt kq (unvisited I Q ∘ π) i
  · rw [if_pos hm]
    obtain ⟨k, v, rfl, h⟩ := hM.mp hm
    unfold unvisited; rw [h]; simp
  · rw [if_neg hm]
    unfold unvisited
    rcases h : I (π i) with _ | ⟨k', v'⟩
    · rfl
    · simp only [List.mem_append, List.mem_singleton]
      have : ¬ some k' = kq := by
        rintro rfl; exact hm (hM.mpr ⟨k', v', rfl, h⟩)
      by_cases hq : some k' ∈ Q
      · simp [hq]
      · simp [hq, this]

/-- The scan's answer is the functionality's answer, for a fresh query. -/
theorem answer_eq (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q)
    (ans : Option (Word w))
    (h1 : ans = none ↔ ¬ ∃ i, Mt kq (unvisited I Q ∘ π) i)
    (h2 : ∀ x, ans = some x → ∃ i k, kq = some k ∧ (unvisited I Q ∘ π) i = some (k, x)) :
    ans = idealAnswer I kq := by
  classical
  cases kq with
  | none =>
    simp only [idealAnswer]
    apply h1.mpr
    rintro ⟨i, k, v, hk, -⟩; cases hk
  | some k =>
    simp only [idealAnswer]
    split_ifs with hex
    · have hc := Classical.choose_spec (Classical.choose_spec hex)
      have hne : ans ≠ none := by
        intro hn
        apply h1.mp hn
        obtain ⟨j, v, hj⟩ := hex
        refine ⟨π.symm j, k, v, rfl, ?_⟩
        simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
        exact ⟨hj, hkq k rfl⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, k', hk', hU⟩ := h2 x hx
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      have := hI _ _ _ _ _ hU.1 hc
      have hU1 := hU.1
      rw [this, hc] at hU1
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hU1
      rw [hx, hU1]
    · apply h1.mpr
      rintro ⟨i, k', v, hk', hU⟩
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      exact hex ⟨π i, v, hU.1⟩

end func

/-! ### Build, Extract, and the experiments -/

section exp

variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn

def RegInv (r : Rg w) : Prop := r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w

theorem other_run (O : Oracle w) (r : Rg w) (m : Mem w) (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).run O (4 * n + 2) r m = PMF.pure (some (Function.update r 2 (two w), m, [])) :=
  (DetExec.skip (step_other r h2 h0) (DetExec.refl _ _)).run_eq
    (step_halt _ (by simp)) _ (by omega)

theorem build_run (O : Oracle w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn (fun _ => Word.zero w) buildCmd) m =
      PMF.pure (some (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp only [setIn, buildCmd]; simp; exact (two_ne_zero' hw).symm
  · simp only [setIn, buildCmd]; simp; exact (one_ne_zero' hw).symm

theorem build_regInv : RegInv (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setIn, iP, iI, iF]

theorem extract_run (O : Oracle w) (r : Rg w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn r extractCmd) m =
      PMF.pure (some (Function.update (setIn r extractCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp [setIn, extractCmd]; exact (two_ne_zero' hw).symm
  · simp [setIn, extractCmd, one]
    exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)

theorem readArr_eq (X U : Fin n → Elem w) (m : Mem w) (hm : MemInv X U m) (hs : Sub U X) :
    readArr n m = U := by
  funext i
  have h0 : m (3 * i + ((0 : Fin 3) : ℕ)) = encElem (U i) 0 := by simpa using (hm i).1
  have h1 : m (3 * i + ((1 : Fin 3) : ℕ)) = encElem (X i) 1 := by simpa using (hm i).2.1
  have h2 : m (3 * i + ((2 : Fin 3) : ℕ)) = encElem (X i) 2 := by simpa using (hm i).2.2
  unfold readArr decElem
  dsimp only
  simp only [h0, h1, h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := fun h => one_ne_zero' hw h.symm
  rcases hs i with h | h
  · rw [h]; simp [encElem, hz]
  · rcases hU : U i with _ | ⟨k, v⟩
    · simp [encElem, hz]
    · rw [hU] at h; rw [← h]; simp [encElem]

theorem loadArr_inv (X : Fin n → Elem w) : MemInv X X (loadArr X) := by
  intro i
  have hi := i.isLt
  have key : ∀ j (hj : j < 3), loadArr X (3 * i + j) = encElem (X i) ⟨j, hj⟩ := by
    intro j hj
    simp only [loadArr]
    rw [dif_pos (by omega)]
    have e1 : (⟨(3 * i + j) / 3, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    have e2 : (⟨(3 * i + j) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨j, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩

/-- Lookups, any adversary: deterministic, fixed traces. -/
theorem lookups_gen (O : Oracle w) (a : OblivHT.Adversary w n) (X : Fin n → Elem w) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w) (U : Fin n → Elem w),
      RegInv r → MemInv X U m → Sub U X →
      ∃ r' m' L, realLookups (scanHT w n) (4 * n + 2) O a T r m h = PMF.pure (some (r', m', h ++ L)) ∧
        L.length = T ∧ (∀ x ∈ L, x.2 = scanTr n) := by
  intro T
  induction T with
  | zero => intro r m h U _ _ _; exact ⟨r, m, [], by simp [realLookups], rfl, by simp⟩
  | succ T ih =>
    intro r m h U ⟨hP, hI, hF⟩ hm hs
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, -, -⟩ :=
      lookup_run hw hn O (a.next h) r m X U hP hI hF hm hs
    have hs1 : Sub (U' (a.next h) U) X := by
      intro i; unfold U'; split_ifs
      · left; rfl
      · exact hs i
    obtain ⟨r2, m2, L, hL, hlen, htr⟩ := ih r1 m1 _ _ ⟨hP1, hI1, hF1⟩ hm1 hs1
    refine ⟨r2, m2, (answer r1, scanTr n) :: L, ?_, by simp [hlen], ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hL]; simp
    · intro x hx; simp at hx; rcases hx with rfl | hx
      · rfl
      · exact htr x hx

/-- Lookups, valid adversary: the history is the ideal one. -/
theorem lookups_valid (O : Oracle w) (a : OblivHT.Adversary w n) (ha : Valid a)
    (π : Equiv.Perm (Fin n)) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w),
      RegInv r → MemInv (a.input ∘ π) (unvisited a.input (queried a h) ∘ π) m →
      ∃ r' m', realLookups (scanHT w n) (4 * n + 2) O a T r m h =
          PMF.pure (some (r', m', idealLookups a (fun _ => scanTr n) T h)) ∧
        MemInv (a.input ∘ π)
          (unvisited a.input (queried a (idealLookups a (fun _ => scanTr n) T h)) ∘ π) m' := by
  intro T
  induction T with
  | zero => intro r m h _ hm; exact ⟨r, m, by simp [realLookups, idealLookups], hm⟩
  | succ T ih =>
    intro r m h ⟨hP, hI, hF⟩ hm
    have hs : Sub (unvisited a.input (queried a h) ∘ π) (a.input ∘ π) :=
      fun i => unvisited_none_or _ _ _
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, hA1, hA2⟩ :=
      lookup_run hw hn O (a.next h) r m _ _ hP hI hF hm hs
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    have hans := answer_eq a.input ha.1 (queried a h) π (a.next h) hkq _ hA1 hA2
    rw [U'_unvisited _ _ _ _ hkq] at hm1
    set x := (idealAnswer a.input (a.next h), scanTr n)
    have hq : queried a (h ++ [x]) = queried a h ++ [a.next h] := queried_snoc a h x
    rw [← hq] at hm1
    obtain ⟨r2, m2, hL, hm2⟩ := ih r1 m1 (h ++ [x]) ⟨hP1, hI1, hF1⟩ hm1
    refine ⟨r2, m2, ?_, ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hans]; exact hL
    · exact hm2

end exp

theorem idealLookups_congr {n : ℕ} (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (h : LHist w),
      (∀ i, h.length < i → i ≤ h.length + T → S i = S' i) →
        idealLookups a S T h = idealLookups a S' T h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' h hS
    simp only [idealLookups]
    rw [hS (h.length + 1) (by omega) (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)

theorem simList_getD (x : Trace) (T i : ℕ) :
    (([] : Trace) :: (List.replicate T x ++ [[]])).getD i [] =
      if i = 0 then [] else if i ≤ T then x else [] := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases h : i < T
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h, show i + 1 ≤ T by omega]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_replicate]
      rcases Nat.lt_or_ge (i - T) 1 with h' | h'
      · have : i - T = 0 := by omega
        rw [this]; simp [show ¬ i + 1 ≤ T by omega]
      · simp [List.getD_eq_getElem?_getD, show ¬ i + 1 ≤ T by omega]

/-- **Full-scan hash table.** For `2 ≤ w` and `n < 2^w`: exact security (error `0`), Build and
Extract cost `0`, each Lookup `4n`. -/
theorem scan_ht (w n : ℕ) (hw : 2 ≤ w) (hn : n < 2 ^ w) :
    HTCost n (scanHT w n) (4 * n + 2) 0 (4 * n) 0 ∧ HTSecure n (scanHT w n) (4 * n + 2) 0 := by
  refine ⟨?_, ?_⟩
  · intro O a T π x hx
    obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
      (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) (loadArr (a.input ∘ π)) []
      (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _) (fun i => Or.inr rfl)
    simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [Option.some.injEq] at hx
    subst hx
    refine ⟨by simp, fun p hp => ?_, by simp⟩
    simp only [List.nil_append] at hp
    rw [htr p hp, scanTr_length]; push_cast; rfl
  · refine ⟨fun T => PMF.pure ([] :: (List.replicate T (scanTr n) ++ [[]])), fun a T ha => ?_⟩
    set H := idealLookups a (fun _ => scanTr n) T []
    have hreal : ∀ O π, realWith (scanHT w n) (4 * n + 2) O a T π =
        PMF.pure (some ([], H, unvisited a.input (queried a H) ∘ π, [])) := by
      intro O π
      have h0 : MemInv (a.input ∘ π) (unvisited a.input (queried a []) ∘ π) (loadArr (a.input ∘ π)) := by
        have : queried a ([] : LHist w) = [] := rfl
        rw [this, unvisited_nil]; exact loadArr_inv hw hn _
      obtain ⟨r2, m2, hL, hm2⟩ := lookups_valid hw hn O a ha π T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) _ [] (build_regInv hw hn) h0
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map]
      rw [readArr_eq hw hn _ _ m2 hm2 (fun i => unvisited_none_or _ _ _)]
    apply OblivRAMLib.close_of_eq _ le_rfl
    simp only [OblivHT.realExp, hreal, OblivHT.idealExp, PMF.pure_bind]
    rw [PMF.bind_const]
    have hS : idealLookups a (fun i => (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD i []) T [] = H := by
      apply idealLookups_congr
      intro i hi1 hi2
      simp at hi1 hi2
      rw [simList_getD, if_neg (by omega), if_pos hi2]
    have g0 : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD 0 [] = [] := by simp
    have gT : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD (T + 1) [] = [] := by
      rw [simList_getD, if_neg (by omega), if_neg (by omega)]
    rw [hS, g0, gT]
    have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a : PMF (Fin n → Fin n)) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun a : Equiv.Perm (Fin n) => ⇑a) :=
      PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp]
    exact PMF.bind_pure_comp _ _

end OblivRAMLib2.ScanHT2

end


-- ===== Solutions.OblivRAMLib2.CLook4 =====
section

/-! # OblivRAMLib2.CLook4 — (bins of 3 slots) the Cuckoo-table lookup: scan bins `b0`, `b1` and the stash

Registers as in `ScanHT` (`3` phase, `4` slot counter, `5–7` read values, `8` found, `9` answer)
plus `11, 12` the two bins and `13` the real-key flag. Register `2` is the stage marker:
`0/1` fresh command, `3` scanning, `2` halted. Slot `i` of the scan has base address
`slotBase`: bin `b0`, bin `b1` (a scratch slot if `b1 = b0`), then the stash slots. A slot
is `(flag, key, value)` (a 4th word is unused here). For each slot: read 3 cells, rewrite the
flag (zero if it matches). -/

namespace OblivRAMLib2.CLook4

open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2 hiding finL

variable {w : ℕ}

def iB0 : Fin (960 + 3) := 11
def iB1 : Fin (960 + 3) := 12
def iQ : Fin (960 + 3) := 13
def three (w : ℕ) : Word w := Word.ofNat w 3
/-- The halted stage marker (`4`: never a command value). -/
def four (w : ℕ) : Word w := Word.ofNat w 4

/-- Leave the lookup: answer in registers `0, 1`, stage marker `four`. -/
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (four w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)

theorem four_ne_one (h4 : 4 < 2 ^ w) : four w ≠ one w :=
  ofNat_ne h4 (by omega) (by norm_num)
theorem four_ne_zero (h4 : 4 < 2 ^ w) : four w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne h4 (by omega) (by norm_num)

/-- Layout: `2^j` bins of 4 words from `T0`, `sp` stash slots of 4 words from `S0`,
a scratch slot at `SCR`. -/
structure Lay where
  j : ℕ
  T0 : ℕ
  S0 : ℕ
  SCR : ℕ
  sp : ℕ

def slotBase (L : Lay) (b0 b1 i : ℕ) : ℕ :=
  if i < 3 then L.T0 + 4 * (3 * b0 + i)
  else if i < 6 then (if b1 = b0 then L.SCR + 4 * (i - 3) else L.T0 + 4 * (3 * b1 + (i - 3)))
  else L.S0 + 4 * (i - 6)

def nS (L : Lay) : ℕ := L.sp + 6

def base (L : Lay) (r : Rg w) (i : ℕ) : ℕ := slotBase L (r iB0).val (r iB1).val i

def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w

instance (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance

def afterC (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mtc r then one w else r iF)) iA (if mtc r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)

/-- Bin index as a word (needs `j ≤ w`). -/
def binW (j : ℕ) (b : Fin (2 ^ j)) : Word w := Word.ofNat w b.val

def start (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update r iQ (r 2)) 2 (three w)) iP (Word.zero w)

def lstep (L : Lay) (r : Rg w) : Op w 960 :=
  if r 2 = three w then
    if (r iP).val = 0 then
      if (r iI).val < nS L then .read (base L r (r iI).val) (rd r iV0 1)
      else .sample 1 Nat.one_pos (fun _ => finL r)
    else if (r iP).val = 1 then .read (base L r (r iI).val + 1) (rd r iV1 2)
    else if (r iP).val = 2 then .read (base L r (r iI).val + 2) (rd r iV2 3)
    else .write (base L r (r iI).val) (if mtc r then Word.zero w else r iV0) (afterC r)
  else if (r iP).val = 0 then
    if r 2 = one w then
      .query (TwoChoice.hp0 (r 1)) (fun x =>
        Function.update (Function.update r iB0 (binW L.j (red w L.j x))) iP (Word.ofNat w 1))
    else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
        Function.update (Function.update r iB0 (binW L.j b)) iP (Word.ofNat w 1))
  else if r 2 = one w then
    .query (TwoChoice.hp1 (r 1)) (fun x => start (Function.update r iB1 (binW L.j (red w L.j x))))
  else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b => start (Function.update r iB1 (binW L.j b)))

def slotTrace (q : ℕ) : Trace := [(false, q), (false, q + 1), (false, q + 2), (true, q)]

/-- The lookup trace for bins `(b0, b1)`. -/
def LT (L : Lay) (b : Fin (2 ^ L.j) × Fin (2 ^ L.j)) : Trace :=
  (List.range (nS L)).flatMap fun i => slotTrace (slotBase L b.1.val b.2.val i)

/-- The machine used in this file: lookups only (other commands just halt-mark). -/
def lookM (L : Lay) : Machine w 960 where
  step r := if r 2 = four w then .halt else lstep L r

/-! ### The scan loop -/

def bodyC (L : Lay) (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let q := base L p.1 i
  let r1 := rd p.1 iV0 1 (p.2 q)
  let r2 := rd r1 iV1 2 (p.2 (q + 1))
  let r3 := rd r2 iV2 3 (p.2 (q + 2))
  (afterC r3, Function.update p.2 q (if mtc r3 then Word.zero w else r3 iV0))

def stC (L : Lay) (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => bodyC L (stC L p j)

/-- Registers that the scan never changes. -/
def Fixed (x : Fin (960 + 3)) : Prop := x.val < 3 ∨ x = iB0 ∨ x = iB1 ∨ x = iQ

theorem fixed_ne {x : Fin (960 + 3)} (hx : Fixed x) :
    x ≠ iP ∧ x ≠ iI ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧ x ≠ iF ∧ x ≠ iA := by
  rcases hx with h | rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp [iP, iI, iV0, iV1, iV2, iF, iA] at h)
  all_goals decide

theorem rd_fixed (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : Fixed x) (hi : i ≠ x) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (fixed_ne hx).1, Function.update_of_ne hi.symm]

theorem afterC_fixed (r : Rg w) (x : Fin (960 + 3)) (hx : Fixed x) : afterC r x = r x := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ := fixed_ne hx
  simp only [afterC]
  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h7,
    Function.update_of_ne h6]

section loop

variable (L : Lay) (r0 : Rg w) (m : Mem w)

/-- Slot `i`'s base address (for the starting registers). -/
def q (i : ℕ) : ℕ := base L r0 i

/-- Slot `i` matches. -/
def Mi (i : ℕ) : Prop := m (q L r0 i) = one w ∧ m (q L r0 i + 1) = r0 1 ∧ r0 iQ = one w

/-- Disjointness of slot cells. -/
def Disj : Prop := ∀ i i' c c', i < nS L → i' < nS L → c < 3 → c' < 3 →
  q L r0 i + c = q L r0 i' + c' → i = i' ∧ c = c'

variable (hw : 2 ≤ w) (hS : nS L < 2 ^ w)
include hw hS

open Classical in
theorem invC (hP : r0 iP = Word.zero w) (hI : r0 iI = Word.zero w) (hF : r0 iF = Word.zero w)
    (hD : Disj L r0) :
    ∀ j ≤ nS L,
      (∀ x, Fixed x → (stC L (r0, m) j).1 x = r0 x) ∧
      (stC L (r0, m) j).1 iP = Word.zero w ∧
      (stC L (r0, m) j).1 iI = Word.ofNat w j ∧
      ((stC L (r0, m) j).1 iF = one w ∨ (stC L (r0, m) j).1 iF = Word.zero w) ∧
      ((stC L (r0, m) j).1 iF = one w ↔ ∃ i < j, Mi L r0 m i) ∧
      ((stC L (r0, m) j).1 iF = one w →
        ∃ i < j, Mi L r0 m i ∧ (stC L (r0, m) j).1 iA = m (q L r0 i + 2)) ∧
      (∀ a, (stC L (r0, m) j).2 a =
        if ∃ i < j, a = q L r0 i ∧ Mi L r0 m i then Word.zero w else m a) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ _ => rfl, hP, by show r0 iI = _; rw [hI, zero_eq_ofNat], Or.inr hF, ?_, ?_, ?_⟩
    · show r0 iF = one w ↔ _
      rw [hF]; constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show r0 iF = one w → _
      rw [hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro a; simp [stC]
  | succ j ih =>
    intro hj
    obtain ⟨hfx, hP', hI', hF01, hFiff, hFA, hmem⟩ := ih (by omega)
    set p := stC L (r0, m) j with hp
    rw [show stC L (r0, m) (j + 1) = bodyC L p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < nS L := by omega
    have hbase : base L p.1 j = q L r0 j := by
      simp only [base, q, hfx iB0 (Or.inr (Or.inl rfl)), hfx iB1 (Or.inr (Or.inr (Or.inl rfl)))]
    -- memory before slot j's cells equals the initial memory
    have hcell : ∀ c < 3, p.2 (q L r0 j + c) = m (q L r0 j + c) := by
      intro c hc
      rw [hmem, if_neg]
      rintro ⟨i, hi, he, -⟩
      have := hD i j 0 c (by omega) hjn (by norm_num) hc (by rw [← he]; ring)
      omega
    set qj := q L r0 j
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 qj)) iV1 2 (p.2 (qj + 1))) iV2 3 (p.2 (qj + 2)) with hr3
    have hbody : bodyC L p = (afterC r3, Function.update p.2 qj
        (if mtc r3 then Word.zero w else r3 iV0)) := by
      simp only [bodyC, hjv, hbase, hr3, qj]
    rw [hbody]
    have r3V0 : r3 iV0 = m qj := by
      rw [← (by simpa using hcell 0 (by norm_num) : p.2 qj = m qj)]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = m (qj + 1) := by rw [← hcell 1 (by norm_num)]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = m (qj + 2) := by rw [← hcell 2 (by norm_num)]; simp [hr3, rd, iV2, iP]
    have r3fx : ∀ x, Fixed x → r3 x = r0 x := by
      intro x hx
      obtain ⟨-, -, h3, h4, h5, -, -⟩ := fixed_ne hx
      rw [hr3, rd_fixed _ _ _ _ x hx h5.symm, rd_fixed _ _ _ _ x hx h4.symm,
        rd_fixed _ _ _ _ x hx h3.symm, hfx x hx]
    have hmt : mtc r3 ↔ Mi L r0 m j := by
      unfold mtc Mi
      rw [r3V0, r3V1, r3fx 1 (Or.inl (by decide)), r3fx iQ (Or.inr (Or.inr (Or.inr rfl)))]
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterC r3 iF = if mtc r3 then one w else p.1 iF := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterC r3 iA = if mtc r3 then m (qj + 2) else p.1 iA := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterC r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun x hx => (afterC_fixed _ x hx).trans (r3fx x hx), by simp [afterC], aI, ?_, ?_, ?_, ?_⟩
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mtc r3
      · rw [if_pos hm3]; simp only [true_iff]; exact ⟨j, by omega, hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr; rw [← hi]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mtc r3
      · rw [if_pos hm3, if_pos hm3]; intro _; exact ⟨j, by omega, hmt.mp hm3, rfl⟩
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro a
      by_cases ha : a = qj
      · subst ha
        rw [Function.update_self]
        by_cases hM : Mi L r0 m j
        · rw [if_pos (hmt.mpr hM), if_pos ⟨j, by omega, rfl, hM⟩]
        · rw [if_neg (fun h => hM (hmt.mp h)), r3V0, if_neg]
          rintro ⟨i, hi, he, hMi⟩
          have := hD i j 0 0 (by omega) hjn (by norm_num) (by norm_num) (by simpa using he.symm)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
          · omega
          · rw [hi'] at hMi; exact hM hMi
      · rw [Function.update_of_ne ha, hmem]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, he, hM⟩; exact ⟨i, by omega, he, hM⟩
        · rintro ⟨i, hi, he, hM⟩
          refine ⟨i, ?_, he, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
          · exact hi'
          · exfalso; apply ha; rw [he, hi']

end loop

/-- Starting registers of the scan, after the two bins are chosen. -/
def r0Of (L : Lay) (r : Rg w) (B0 B1 : Fin (2 ^ L.j)) : Rg w :=
  start (Function.update (Function.update (Function.update r iB0 (binW L.j B0)) iP (Word.ofNat w 1))
    iB1 (binW L.j B1))

theorem binW_val (L : Lay) (hjw : L.j ≤ w) (b : Fin (2 ^ L.j)) : (binW (w := w) L.j b).val = b.val :=
  ofNat_val (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hjw))

theorem r0Of_spec (L : Lay) (hjw : L.j ≤ w) (r : Rg w) (B0 B1 : Fin (2 ^ L.j)) (h0 : r 0 = one w)
    (hI : r iI = Word.zero w) (hF : r iF = Word.zero w) :
    (r0Of L r B0 B1) 0 = one w ∧ (r0Of L r B0 B1) 1 = r 1 ∧ (r0Of L r B0 B1) 2 = three w ∧
    (r0Of L r B0 B1) iP = Word.zero w ∧ (r0Of L r B0 B1) iI = Word.zero w ∧
    (r0Of L r B0 B1) iF = Word.zero w ∧ (r0Of L r B0 B1) iQ = r 2 ∧
    ((r0Of L r B0 B1) iB0).val = B0.val ∧ ((r0Of L r B0 B1) iB1).val = B1.val := by
  have hI' : r 4 = Word.zero w := hI
  have hF' : r 8 = Word.zero w := hF
  simp only [r0Of, start]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [iP, iQ, iB0, iB1, h0]
  · simp [iP, iQ, iB0, iB1]
  · simp [iP, iQ]
  · simp
  · simp [iP, iQ, iB0, iB1, iI, hI']
  · simp [iP, iQ, iB0, iB1, iF, hF']
  · simp [iP, iQ, iB0, iB1]
  · simp [iP, iQ, iB0, iB1, binW_val L hjw]
  · simp [iP, iQ, iB1, binW_val L hjw]

/-- Disjointness of the scanned slots from the layout. -/
theorem disj_of (L : Lay) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) (r0 : Rg w)
    (hb0 : (r0 iB0).val < 2 ^ L.j) (hb1 : (r0 iB1).val < 2 ^ L.j) : Disj L r0 := by
  intro i i' c c' hi hi' hc hc' he
  simp only [q, base, slotBase] at he
  split_ifs at he <;> omega

/-! ### Execution -/

section exec

variable (L : Lay) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : nS L < 2 ^ w) (M : Machine w 960)
  (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ four w → r 2 ≠ two w → M.step r = lstep L r)
include hw h4 hS hM

theorem three_ne_two : three w ≠ four w :=
  ofNat_ne (lt_pow hw (by norm_num)) h4 (by norm_num)
theorem three_ne_one : three w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)

theorem bodyC_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < nS L)
    (h0 : p.1 0 = one w) (h2 : p.1 2 = three w) (hP : p.1 iP = Word.zero w)
    (hI : (p.1 iI).val = j) :
    DetExec M O p.1 p.2 (bodyC L p).1 (bodyC L p).2 (slotTrace (base L p.1 j)) 4 := by
  set i := (p.1 iI).val with hi
  set qq := base L p.1 i
  set r1 := rd p.1 iV0 1 (p.2 qq)
  set r2 := rd r1 iV1 2 (p.2 (qq + 1))
  set r3 := rd r2 iV2 3 (p.2 (qq + 2))
  have h2' : p.1 2 ≠ four w := by rw [h2]; exact three_ne_two L hw h4 hS M hM
  have h2t : p.1 2 ≠ two w := by
    rw [h2]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
  have l1 : ∀ x, Fixed x → r1 x = p.1 x := fun x hx => rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.1.symm
  have l2 : ∀ x, Fixed x → r2 x = p.1 x := fun x hx =>
    (rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.2.1.symm).trans (l1 x hx)
  have l3 : ∀ x, Fixed x → r3 x = p.1 x := fun x hx =>
    (rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.2.2.1.symm).trans (l2 x hx)
  have f0 : Fixed 0 := Or.inl (by decide)
  have f2 : Fixed 2 := Or.inl (by decide)
  have fB0 : Fixed iB0 := Or.inr (Or.inl rfl)
  have fB1 : Fixed iB1 := Or.inr (Or.inr (Or.inl rfl))
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have B1 : base L r1 i = qq := by simp only [base, qq, l1 iB0 fB0, l1 iB1 fB1]
  have B2 : base L r2 i = qq := by simp only [base, qq, l2 iB0 fB0, l2 iB1 fB1]
  have B3 : base L r3 i = qq := by simp only [base, qq, l3 iB0 fB0, l3 iB1 fB1]
  have s1 : M.step p.1 = .read qq (rd p.1 iV0 1) := by
    rw [hM _ h0 h2' h2t]; simp only [lstep, h2, if_true]
    rw [if_pos (by rw [hP]; rfl), if_pos (by omega)]
  have s2 : M.step r1 = .read (qq + 1) (rd r1 iV1 2) := by
    rw [hM _ (by rw [l1 0 f0, h0]) (by rw [l1 2 f2]; exact h2') (by rw [l1 2 f2]; exact h2t)]
    simp only [lstep, l1 2 f2, h2, if_true]
    rw [if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]),
      if_pos (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]), I1, B1]
  have s3 : M.step r2 = .read (qq + 2) (rd r2 iV2 3) := by
    rw [hM _ (by rw [l2 0 f0, h0]) (by rw [l2 2 f2]; exact h2') (by rw [l2 2 f2]; exact h2t)]
    simp only [lstep, l2 2 f2, h2, if_true]
    rw [if_neg (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]),
      if_neg (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]),
      if_pos (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]), I2, B2]
  have s4 : M.step r3 = .write qq (if mtc r3 then Word.zero w else r3 iV0) (afterC r3) := by
    rw [hM _ (by rw [l3 0 f0, h0]) (by rw [l3 2 f2]; exact h2') (by rw [l3 2 f2]; exact h2t)]
    simp only [lstep, l3 2 f2, h2, if_true]
    rw [if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]),
      if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]),
      if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]), I3, B3]
  have hb : bodyC L p = (afterC r3, Function.update p.2 qq (if mtc r3 then Word.zero w else r3 iV0)) := rfl
  rw [hb, ← hI]
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [slotTrace, qq]) rfl

/-- The scanning phase: from a scanning-start state to the halted state. -/
theorem scan_exec (O : Oracle w) (r0 : Rg w) (m : Mem w) (h0 : r0 0 = one w)
    (h2 : r0 2 = three w) (hP : r0 iP = Word.zero w) (hI : r0 iI = Word.zero w)
    (hF : r0 iF = Word.zero w) (hD : Disj L r0) :
    DetExec M O r0 m (finL (stC L (r0, m) (nS L)).1) (stC L (r0, m) (nS L)).2
      ((List.range (nS L)).flatMap fun i => slotTrace (q L r0 i)) (nS L * 4 + 1) := by
  have hinv := invC L r0 m hw hS hP hI hF hD
  have hloop := DetExec.iter (M := M) (O := O) (fun j => (stC L (r0, m) j).1)
    (fun j => (stC L (r0, m) j).2) (fun i => slotTrace (q L r0 i)) 4 (nS L) (fun j hj => by
      obtain ⟨hfx, hP', hI', -⟩ := hinv j hj.le
      have hb : base L (stC L (r0, m) j).1 j = q L r0 j := by
        simp only [base, q, hfx iB0 (Or.inr (Or.inl rfl)), hfx iB1 (Or.inr (Or.inr (Or.inl rfl)))]
      have := bodyC_exec L hw h4 hS M hM O (stC L (r0, m) j) j hj
        (by rw [hfx 0 (Or.inl (by decide)), h0]) (by rw [hfx 2 (Or.inl (by decide)), h2]) hP'
        (by rw [hI']; exact ofNat_val (by omega))
      rw [hb] at this; exact this)
  obtain ⟨hfx, hP', hI', -⟩ := hinv (nS L) le_rfl
  set pn := stC L (r0, m) (nS L)
  have hfin : M.step pn.1 = .sample 1 Nat.one_pos (fun _ => finL pn.1) := by
    rw [hM _ (by rw [hfx 0 (Or.inl (by decide)), h0])
      (by rw [hfx 2 (Or.inl (by decide)), h2]; exact three_ne_two L hw h4 hS M hM)
      (by rw [hfx 2 (Or.inl (by decide)), h2]
          exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num))]
    simp only [lstep, hfx 2 (Or.inl (by decide)), h2, if_true]
    rw [if_pos (by rw [hP']; rfl), if_neg (by rw [hI', ofNat_val hS]; exact lt_irrefl _)]
  exact (hloop.trans (DetExec.skip hfin (DetExec.refl _ _))).cast (by simp) (by ring)

variable (hjw : L.j ≤ w) (hH : ∀ r : Rg w, r 2 = four w → M.step r = .halt)
include hjw hH

theorem lookup_real_exec (O : Oracle w) (r : Rg w) (m : Mem w) (h0 : r 0 = one w)
    (h2 : r 2 = one w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) :
    let B := TwoChoice.hsh L.j O (r 1)
    let p := stC L (r0Of L r B.1 B.2, m) (nS L)
    ∀ f, nS L * 4 + 3 < f → M.run O f r m = PMF.pure (some (finL p.1, p.2, LT L B)) := by
  intro B p f hf
  have h2' : r 2 ≠ four w := by rw [h2]; exact (four_ne_one h4).symm
  have hthree : r 2 ≠ three w := by rw [h2]; exact (three_ne_one L hw h4 hS M hM).symm
  set r1 := Function.update (Function.update r iB0 (binW L.j B.1)) iP (Word.ofNat w 1)
  have s1 : M.step r = .query (TwoChoice.hp0 (r 1)) (fun x =>
      Function.update (Function.update r iB0 (binW L.j (red w L.j x))) iP (Word.ofNat w 1)) := by
    rw [hM _ h0 h2' (by rw [h2]; exact (two_ne_one hw).symm)]
    simp only [lstep, if_neg hthree]; rw [if_pos (by rw [hP]; rfl), if_pos h2]
  have r1_2 : r1 2 = one w := by simp [r1, iP, iB0, h2]
  have r1_0 : r1 0 = one w := by simp [r1, iP, iB0, h0]
  have r1_1 : r1 1 = r 1 := by simp [r1, iP, iB0]
  have s2 : M.step r1 = .query (TwoChoice.hp1 (r 1)) (fun x =>
      start (Function.update r1 iB1 (binW L.j (red w L.j x)))) := by
    rw [hM _ r1_0 (by rw [r1_2]; exact (four_ne_one h4).symm) (by rw [r1_2]; exact (two_ne_one hw).symm)]
    simp only [lstep, r1_2, if_neg (three_ne_one L hw h4 hS M hM).symm, if_true, r1_1]
    rw [if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))])]
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := r0Of_spec L hjw r B.1 B.2 h0 hI hF
  have hD : Disj L (r0Of L r B.1 B.2) := disj_of L hL1 hL2 _
    (by rw [gB0]; exact B.1.isLt) (by rw [gB1]; exact B.2.isLt)
  have hscan := scan_exec L hw h4 hS M hM O (r0Of L r B.1 B.2) m g0 g2 gP gI gF hD
  have hq : ∀ i, q L (r0Of L r B.1 B.2) i = slotBase L B.1.val B.2.val i := by
    intro i; simp only [q, base, gB0, gB1]
  have hex := DetExec.query s1 (DetExec.query s2 hscan)
  have hhalt : M.step (finL p.1) = .halt := hH _ (by simp [finL, iP, iI, iF])
  have := hex.run_eq hhalt f (by omega)
  rw [this]; simp only [LT, hq]; rfl

theorem lookup_none_run (O : Oracle w) (r : Rg w) (m : Mem w) (h0 : r 0 = one w)
    (h2 : r 2 = Word.zero w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) :
    ∀ f, nS L * 4 + 3 < f → M.run O f r m =
      (PMF.uniformOfFintype (Fin (2 ^ L.j) × Fin (2 ^ L.j))).map (fun B =>
        let p := stC L (r0Of L r B.1 B.2, m) (nS L)
        some (finL p.1, p.2, LT L B)) := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have h2' : r 2 ≠ four w := by rw [h2]; exact (four_ne_zero h4).symm
  have hthree : r 2 ≠ three w := by
    rw [h2]; exact fun h => (ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num))
      (by norm_num : (3 : ℕ) ≠ 0)) (h.symm.trans zero_eq_ofNat)
  have hone : r 2 ≠ one w := by rw [h2]; exact (one_ne_zero' hw).symm
  have s1 : M.step r = .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
      Function.update (Function.update r iB0 (binW L.j b)) iP (Word.ofNat w 1)) := by
    rw [hM _ h0 h2' (by rw [h2]; exact (ScanHT2.two_ne_zero' hw).symm)]
    simp only [lstep, if_neg hthree]; rw [if_pos (by rw [hP]; rfl), if_neg hone]
  rw [show g + 2 = (g + 1) + 1 from rfl, Machine.run_succ_sample M O _ r m s1, uniform_prod,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun b0 => ?_)
  set r1 := Function.update (Function.update r iB0 (binW L.j b0)) iP (Word.ofNat w 1)
  have r1_2 : r1 2 = Word.zero w := by simp [r1, iP, iB0, h2]
  have r1_0 : r1 0 = one w := by simp [r1, iP, iB0, h0]
  have s2 : M.step r1 = .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
      start (Function.update r1 iB1 (binW L.j b))) := by
    rw [hM _ r1_0 (by rw [r1_2]; exact (four_ne_zero h4).symm)
      (by rw [r1_2]; exact (ScanHT2.two_ne_zero' hw).symm)]
    have hz3 : Word.zero w ≠ three w := fun h => hthree (h2.trans h)
    have hz1 : Word.zero w ≠ one w := fun h => hone (h2.trans h)
    simp only [lstep, r1_2]
    rw [if_neg hz3, if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]),
      if_neg hz1]
  rw [Machine.run_succ_sample M O _ r1 m s2, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun b1 => ?_)
  obtain ⟨g0, -, g2, gP, gI, gF, -, gB0, gB1⟩ := r0Of_spec L hjw r b0 b1 h0 hI hF
  have hD : Disj L (r0Of L r b0 b1) := disj_of L hL1 hL2 _
    (by rw [gB0]; exact b0.isLt) (by rw [gB1]; exact b1.isLt)
  have hscan := scan_exec L hw h4 hS M hM O (r0Of L r b0 b1) m g0 g2 gP gI gF hD
  have hq : ∀ i, q L (r0Of L r b0 b1) i = slotBase L b0.val b1.val i := by
    intro i; simp only [q, base, gB0, gB1]
  set p := stC L (r0Of L r b0 b1, m) (nS L)
  have hhalt : M.step (finL p.1) = .halt := hH _ (by simp [finL, iP, iI, iF])
  have := hscan.run_eq hhalt g (by omega)
  change M.run O g (r0Of L r b0 b1) m = _ at this
  simp only [Function.comp_apply]
  rw [show start (Function.update r1 iB1 (binW L.j b1)) = r0Of L r b0 b1 from rfl, this]
  simp only [LT, hq]; rfl

end exec

end OblivRAMLib2.CLook4

end


-- ===== Solutions.OblivRAMLib2.Embed3 =====
section

/-! # OblivRAMLib2.Embed3 — fixed-address circuits as machines, with a two-word gate counter

As `Embed`, but the gate index is `(r 960).val * 2^w + (r 962).val`, so circuits with up
to `2^(2w)` gates can be embedded.


`embed c` executes an `OblivCircuit` circuit gate by gate: for a gate touching `k` cells it reads
the `k` cells into registers `3, …, 3+k-1`, then writes the `k` outputs, then advances the gate
counter (register `962`; register `961` counts sub-steps). Randomness is fixed to `ρ = 0`,
so for deterministic circuits (`m = 1`) this is the circuit's behaviour. The trace is the fixed
sequence of reads and writes of the gate addresses: cost `2 · cost c`. -/

namespace OblivRAMLib2.Embed3

open OblivRAM OblivRAMLib

variable {w : ℕ}

abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)

def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def iGh : Fin (960 + 3) := 960

/-- The gate index. -/
def idx (r : Regs w 960) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (960 + 3) := ⟨(3 + j) % 963, Nat.mod_lt _ (by norm_num)⟩

def vals (r : Regs w 960) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)

def rho0 (g : G w) : Fin g.m := ⟨0, g.m_pos⟩

/-- The tape with all draws `0`. -/
def zeroTape : (c : Circ w) → OblivCircuit.Circuit.Tape c
  | [] => PUnit.unit
  | g :: c => (rho0 g, zeroTape c)

def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?

def embed (c : Circ w) : Machine w 960 where
  step r :=
    match gateAt c (idx r) with
    | none => .halt
    | some g =>
      if hj : (r iJ).val < g.k then
        .read (g.addr ⟨(r iJ).val, hj⟩)
          (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
            (Word.ofNat w ((r iJ).val + 1)))
      else if hj2 : (r iJ).val < 2 * g.k then
        .write (g.addr ⟨(r iJ).val - g.k, by omega⟩)
          (g.f (vals r g.k) (rho0 g) ⟨(r iJ).val - g.k, by omega⟩)
          (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
      else .sample 1 Nat.one_pos (fun _ => Function.update (Function.update (Function.update r iG
          (Word.ofNat w ((idx r + 1) % 2 ^ w))) iGh (Word.ofNat w ((idx r + 1) / 2 ^ w))) iJ
          (Word.ofNat w 0))

def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0

def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))

def circTrace (c : Circ w) : Trace := c.flatMap gateTrace

theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring

theorem vReg_ne_J {j : ℕ} (hj : j < 957) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; simp [vReg, iJ, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)] at this
  omega
theorem vReg_ne_G {j : ℕ} (hj : j < 957) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; simp [vReg, iG, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)] at this
  omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 957) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; simp [vReg, iGh, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)] at this
  omega
theorem vReg_inj {i j : ℕ} (hi : i < 957) (hj : j < 957) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 963 by omega),
    Nat.mod_eq_of_lt (show 3 + i < 963 by omega)] at this
  exact this

theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h

/-- Memory after the first `j` writes of gate `g` (outputs computed from `mem`). -/
noncomputable def memW (g : G w) (mem : Mem w) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem j) (g.addr ⟨j, h⟩)
        (g.f (fun i => mem (g.addr i)) (rho0 g) ⟨j, h⟩)
    else memW g mem j

theorem memW_apply (g : G w) (mem : Mem w) :
    ∀ j ≤ g.k, ∀ a, memW g mem j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) (rho0 g) (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]

theorem memW_full (g : G w) (mem : Mem w) : memW g mem g.k = g.apply mem (rho0 g) := by
  funext a
  rw [memW_apply g mem g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]


section exec

variable (c : Circ w) (O : Oracle w)

theorem step_eq_read (r : Regs w 960) (g : G w) (hg : gateAt c (idx r) = some g)
    (hj : (r iJ).val < g.k) :
    (embed c).step r = .read (g.addr ⟨(r iJ).val, hj⟩)
      (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
        (Word.ofNat w ((r iJ).val + 1))) := by
  simp only [embed, hg, dif_pos hj]

theorem step_eq_read' (r : Regs w 960) (g : G w) (hg : gateAt c (idx r) = some g)
    (j : ℕ) (hJ : (r iJ).val = j) (hj : j < g.k) :
    (embed c).step r = .read (g.addr ⟨j, hj⟩)
      (fun v => Function.update (Function.update r (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
  subst hJ; exact step_eq_read c r g hg hj

theorem step_eq_write (r : Regs w 960) (g : G w) (hg : gateAt c (idx r) = some g)
    (hj : ¬ (r iJ).val < g.k) (hj2 : (r iJ).val < 2 * g.k) :
    (embed c).step r = .write (g.addr ⟨(r iJ).val - g.k, by omega⟩)
      (g.f (vals r g.k) (rho0 g) ⟨(r iJ).val - g.k, by omega⟩)
      (Function.update r iJ (Word.ofNat w ((r iJ).val + 1))) := by
  simp only [embed, hg, dif_neg hj, dif_pos hj2]

theorem step_eq_write' (r : Regs w 960) (g : G w) (hg : gateAt c (idx r) = some g)
    (j : ℕ) (hJ : (r iJ).val = g.k + j) (hj : j < g.k) :
    (embed c).step r = .write (g.addr ⟨j, hj⟩) (g.f (vals r g.k) (rho0 g) ⟨j, hj⟩)
      (Function.update r iJ (Word.ofNat w (g.k + j + 1))) := by
  have hfin : (⟨(r iJ).val - g.k, by omega⟩ : Fin g.k) = ⟨j, hj⟩ := Fin.ext (by simp; omega)
  rw [step_eq_write c r g hg (by omega) (by omega), hfin, hJ]

theorem step_eq_skip (r : Regs w 960) (g : G w) (hg : gateAt c (idx r) = some g)
    (hj : ¬ (r iJ).val < g.k) (hj2 : ¬ (r iJ).val < 2 * g.k) :
    (embed c).step r = .sample 1 Nat.one_pos (fun _ => Function.update (Function.update
          (Function.update r iG (Word.ofNat w ((idx r + 1) % 2 ^ w))) iGh
          (Word.ofNat w ((idx r + 1) / 2 ^ w))) iJ (Word.ofNat w 0)) := by
  simp only [embed, hg, dif_neg hj, dif_neg hj2]

theorem step_eq_halt (r : Regs w 960) (hg : gateAt c (idx r) = none) :
    (embed c).step r = .halt := by
  simp only [embed, hg]

/-- Registers not touched by the embedding of a circuit of arity `≤ K`. -/
def Kept (K : ℕ) (i : Fin (960 + 3)) : Prop :=
  (∀ j < K, i ≠ vReg j) ∧ i ≠ iJ ∧ i ≠ iG ∧ i ≠ iGh

theorem idx_upd (r : Regs w 960) (i : Fin (960 + 3)) (v : Word w) (h1 : i ≠ iG)
    (h2 : i ≠ iGh) : idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]

theorem gate_exec (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 957)
    (K : ℕ) (hK : g.k ≤ K)
    (h2k : 2 * g.k < 2 ^ w) (hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Regs w 960) (mem : Mem w) (hG : idx r = gi) (hJ : (r iJ).val = 0) :
    ∃ r'', DetExec (embed c) O r mem r'' (g.apply mem (rho0 g)) (gateTrace g) (2 * g.k + 1) ∧
      idx r'' = gi + 1 ∧ (r'' iJ).val = 0 ∧ ∀ i, Kept K i → r'' i = r i := by
  have hJG : iJ ≠ iG := by decide
  have hJGh : iJ ≠ iGh := by decide
  have hGGh : iG ≠ iGh := by decide
  -- reads
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec (embed c) O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = idx r ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ ∀ i, Kept K i → rj i = r i := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, rfl, hJ, fun i hi => by omega,
        fun _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hs := step_eq_read' c rj g (by rw [hG', hG]; exact hg) j hJ' (by omega)
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi
        rw [Function.update_of_ne hi.2.1, Function.update_of_ne (hi.1 j (by omega)), hKp i hi]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  -- writes
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec (embed c) O rk mem r' (memW g mem j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = idx rk ∧
      (r' iJ).val = g.k + j ∧ ∀ i, i ≠ iJ → r' i = rk i := by
    intro j
    induction j with
    | zero => intro _; exact ⟨rk, by simpa [memW] using DetExec.refl _ _, rfl, by simp [hJk],
        fun _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hs := step_eq_write' c rj g (by rw [hG', hGk, hG]; exact hg) j hJ' (by omega)
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hVk i i.isLt]; simp [addrN]
      rw [hvals] at hs
      have hm : memW g mem (j + 1) = Function.update (memW g mem j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) (rho0 g) ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm]
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hs := step_eq_skip c rw' g (by rw [hGw, hGk, hG]; exact hg) (by omega) (by omega)
  rw [← memW_full g mem]
  refine ⟨_, ((hexk.trans hexw).trans (DetExec.skip hs (DetExec.refl _ _))).cast ?_ ?_, ?_, ?_, ?_⟩
  · simp [gateTrace]
  · omega
  · have hidx : idx rw' = gi := by rw [hGw, hGk, hG]
    rw [hidx]
    unfold idx
    rw [Function.update_of_ne (Ne.symm hJG), Function.update_of_ne (Ne.symm hJGh),
      Function.update_self, Function.update_of_ne hGGh, Function.update_self]
    have hp := Nat.two_pow_pos w
    rw [ofNat_val (Nat.mod_lt _ hp), ofNat_val (Nat.div_lt_of_lt_mul hgi)]
    exact Nat.div_add_mod' (gi + 1) (2 ^ w)
  · rw [Function.update_self]; exact ofNat_val (Nat.two_pow_pos w)
  · intro i hi
    rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.2.2.2, Function.update_of_ne hi.2.2.1,
      hKw i hi.2.1, hKk i hi]

end exec

/-- A circuit runs as a deterministic machine execution (with the zero tape), with trace
`circTrace c` (length `2 · cost c`), then halts. -/
theorem circuit_exec (c : Circ w) (O : Oracle w) (hlen : c.length < 2 ^ w * 2 ^ w) (K : ℕ)
    (hK1 : K ≤ 957) (hk : OblivCircuit.Circuit.MaxArity c K) (h2k : ∀ g ∈ c, 2 * g.k < 2 ^ w) :
    ∀ n gi (r : Regs w 960) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      idx r = gi → (r iJ).val = 0 →
      ∃ r', DetExec (embed c) O r mem r' (OblivCircuit.Circuit.run d (zeroTape d) mem)
        (circTrace d) (2 * OblivCircuit.Circuit.cost d + n) ∧ (embed c).step r' = .halt ∧
        ∀ i, Kept K i → r' i = r i := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hG hJ
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    refine ⟨r, by simpa [OblivCircuit.Circuit.run, circTrace, OblivCircuit.Circuit.cost]
      using DetExec.refl _ _, step_eq_halt c r ?_, fun _ _ => rfl⟩
    rw [hG, gateAt, hd]; rfl
  | succ n ih =>
    intro gi r mem d hn hd hG hJ
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    obtain ⟨r1, hex1, hG1, hJ1, hK1'⟩ := gate_exec c O g gi hg ((hk g hgmem).trans hK1) K (hk g hgmem)
      (h2k g hgmem) (by omega) r mem hG hJ
    have hd' : c.drop (gi + 1) = d' := by
      rw [← List.drop_drop, hd]; rfl
    obtain ⟨r2, hex2, hh, hK2⟩ := ih (gi + 1) r1 _ d' (by omega) hd' hG1 hJ1
    refine ⟨r2, (hex1.trans hex2).cast ?_ ?_, hh, fun i hi => (hK2 i hi).trans (hK1' i hi)⟩
    · simp [circTrace]
    · simp [OblivCircuit.Circuit.cost]; ring

/-- **Circuit embedding.** For a circuit with fewer than `2^w` gates, arity `≤ 957` and `2k < 2^w`
per gate, the machine `embed c` started with registers `961, 962` at zero transforms memory
exactly as the circuit with the zero tape (for deterministic circuits: the circuit), with the
fixed trace `circTrace c` of length `2 · cost c`, within `2 · cost c + |c| + 1` operations. -/
theorem run_embed (c : Circ w) (O : Oracle w) (hlen : c.length < 2 ^ w * 2 ^ w) (K : ℕ)
    (hK1 : K ≤ 957) (hk : OblivCircuit.Circuit.MaxArity c K) (h2k : ∀ g ∈ c, 2 * g.k < 2 ^ w)
    (r : Regs w 960) (mem : Mem w) (hG : idx r = 0) (hJ : (r iJ).val = 0) :
    ∃ r', (∀ f, 2 * OblivCircuit.Circuit.cost c + c.length < f →
      (embed c).run O f r mem =
        PMF.pure (some (r', OblivCircuit.Circuit.run c (zeroTape c) mem, circTrace c))) ∧
      (∀ i, Kept K i → r' i = r i) ∧
      DetExec (embed c) O r mem r' (OblivCircuit.Circuit.run c (zeroTape c) mem) (circTrace c)
        (2 * OblivCircuit.Circuit.cost c + c.length) ∧ (embed c).step r' = .halt := by
  obtain ⟨r', hex, hh, hK⟩ := circuit_exec c O hlen K hK1 hk h2k c.length 0 r mem c (by simp)
    (by simp) hG hJ
  exact ⟨r', fun f hf => hex.run_eq hh f hf, hK, by simpa using hex, hh⟩

end OblivRAMLib2.Embed3

end


-- ===== Solutions.OblivRAMLib2.CkxMach =====
section

/-! # OblivRAMLib2.CkxMach — the Cuckoo-table machine: dispatcher, hash loop, wrapped circuits -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxMach

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3

variable {w K : ℕ}

/-- Invariant of a successor operation. -/
def OpInv (P : Regs w K → Prop) : Op w K → Prop
  | .read _ nx => ∀ v, P (nx v)
  | .write _ _ nx => P nx
  | .sample _ _ nx => ∀ i, P (nx i)
  | .query _ nx => ∀ v, P (nx v)
  | .halt => True

theorem transfer {M1 M2 : Machine w K} {O : Oracle w} (P : Regs w K → Prop)
    (hS : ∀ r, P r → M1.step r ≠ .halt → M2.step r = M1.step r)
    (hP : ∀ r, P r → OpInv P (M1.step r)) {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M1 O r m r' m' t k) (hr : P r) :
    DetExec M2 O r m r' m' t k ∧ P r' := by
  induction h with
  | refl => exact ⟨DetExec.refl _ _, hr⟩
  | @read r m a nx r' m' t k hs _ ih =>
    have h1 := hP r hr; rw [hs] at h1
    obtain ⟨d2, i2⟩ := ih (h1 (m a))
    exact ⟨DetExec.read (by rw [hS r hr (by rw [hs]; intro h; cases h)]; exact hs) d2, i2⟩
  | @write r m a v nx r' m' t k hs _ ih =>
    have h1 := hP r hr; rw [hs] at h1
    obtain ⟨d2, i2⟩ := ih h1
    exact ⟨DetExec.write (by rw [hS r hr (by rw [hs]; intro h; cases h)]; exact hs) d2, i2⟩
  | @skip r m hk nx r' m' t k hs _ ih =>
    have h1 := hP r hr; rw [hs] at h1
    obtain ⟨d2, i2⟩ := ih (h1 0)
    exact ⟨DetExec.skip (by rw [hS r hr (by rw [hs]; intro h; cases h)]; exact hs) d2, i2⟩
  | @query r m x nx r' m' t k hs _ ih =>
    have h1 := hP r hr; rw [hs] at h1
    obtain ⟨d2, i2⟩ := ih (h1 (O x))
    exact ⟨DetExec.query (by rw [hS r hr (by rw [hs]; intro h; cases h)]; exact hs) d2, i2⟩

/-- Registers `0, 1, 2` agree with those of `r0`. -/
def Low (r0 r : Regs w 960) : Prop := ∀ i : Fin (960 + 3), i.val < 3 → r i = r0 i

theorem vReg_val {j : ℕ} (hj : j < 8) : (vReg j).val = 3 + j := by
  simp only [vReg]; omega

theorem embed_low (c : Circ w) (hk : OblivCircuit.Circuit.MaxArity c 8) (r0 r : Regs w 960)
    (hr : Low r0 r) : OpInv (Low r0) ((embed c).step r) := by
  simp only [embed]
  rcases hg : gateAt c (idx r) with _ | g
  · trivial
  · have hgc : g ∈ c := List.mem_of_mem_drop (List.mem_of_mem_head? hg)
    have hk8 := hk g hgc
    simp only
    split_ifs with hj hj2
    · intro v i hi
      have h1 : i ≠ iJ := by intro e; subst e; simp [iJ] at hi
      have h2 : i ≠ vReg (r iJ).val := by
        intro e; rw [e, vReg_val (by omega)] at hi; omega
      beta_reduce
      rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hr i hi
    · intro i hi
      have h1 : i ≠ iJ := by intro e; subst e; simp [iJ] at hi
      rw [Function.update_of_ne h1]; exact hr i hi
    · intro _ i hi
      have h1 : i ≠ iJ := by intro e; subst e; simp [iJ] at hi
      have h2 : i ≠ iGh := by intro e; subst e; simp [iGh] at hi
      have h3 : i ≠ iG := by intro e; subst e; simp [iG] at hi
      beta_reduce
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
      exact hr i hi

/-! ### The machine -/

def hph : Fin (960 + 3) := 20
def hc : Fin (960 + 3) := 21
def hk : Fin (960 + 3) := 22
def hb0 : Fin (960 + 3) := 23
def hb1 : Fin (960 + 3) := 24

def zR : Rg w := fun _ => Word.zero w
/-- Hash-loop state before element `i`. -/
def hS (i : ℕ) : Rg w := Function.update zR hc (Word.ofNat w i)

def hstep (n d j : ℕ) (r : Rg w) : Op w 960 :=
  if (r hph).val = 0 then
    if (r hc).val < n then
      .read (3 * (r hc).val + 1) (fun v => Function.update (Function.update r hk v) hph
        (Word.ofNat w 1))
    else .sample 1 Nat.one_pos (fun _ => Function.update r 0 (CLook4.three w))
  else if (r hph).val = 1 then
    .query (TwoChoice.hp0 (r hk)) (fun x => Function.update (Function.update r hb0
      (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 2))
  else if (r hph).val = 2 then
    .query (TwoChoice.hp1 (r hk)) (fun x => Function.update (Function.update r hb1
      (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 3))
  else if (r hph).val = 3 then
    .write (CkWin.cl d (2 * (r hc).val) 5) (r hb0) (Function.update r hph (Word.ofNat w 4))
  else .write (CkWin.cl d (2 * (r hc).val + 1) 5) (r hb1) (hS ((r hc).val + 1))

def cleanup (r : Rg w) : Rg w := fun i =>
  if i = 2 then two w
  else if i = iP ∨ i = iI ∨ i = iF ∨ i = iGh ∨ i = iJ ∨ i = iG then Word.zero w else r i

def wrapOp (r : Rg w) : Op w 960 → Op w 960
  | .halt => .sample 1 Nat.one_pos (fun _ => cleanup r)
  | op => op

def cM (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) : Machine w 960 where
  step r := if r 2 = two w then .halt
    else if r 0 = one w then CLook4.lstep Ly r
    else if r 0 = two w then wrapOp r ((embed cE).step r)
    else if r 0 = CLook4.three w then wrapOp r ((embed cB).step r)
    else hstep n d j r

theorem wrapOp_ne (r : Rg w) (op : Op w 960) (h : op ≠ .halt) : wrapOp r op = op := by
  cases op <;> first | rfl | exact absurd rfl h

theorem wne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := ofNat_ne ha hb h

section hash

variable (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) (hw : 3 ≤ w)
include hw

theorem p8 {a : ℕ} (ha : a < 8) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)

theorem zero_ne (a : ℕ) (ha : 0 < a) (ha8 : a < 8) : Word.zero w ≠ Word.ofNat w a := by
  rw [zero_eq_ofNat]; exact wne (p8 hw (by norm_num)) (p8 hw ha8) (by omega)

theorem step_hash (r : Rg w) (h0 : r 0 = Word.zero w) (h2 : r 2 = Word.zero w) :
    (cM Ly n d j cB cE).step r = hstep n d j r := by
  have e2 : Word.zero w ≠ two w := zero_ne hw 2 (by norm_num) (by norm_num)
  have e1 : Word.zero w ≠ one w := zero_ne hw 1 (by norm_num) (by norm_num)
  have e3 : Word.zero w ≠ CLook4.three w := zero_ne hw 3 (by norm_num) (by norm_num)
  simp only [cM, h0, h2, if_neg e2, if_neg e1, if_neg e3]

end hash

/-! ### The hash loop -/

/-- The bin word of endpoint `t` of element `i` (key read from cell `3i+1`). -/
def hv (j : ℕ) (O : Oracle w) (m : Mem w) (i t : ℕ) : Word w :=
  Word.ofNat w (red w j (O (if t = 0 then TwoChoice.hp0 (m (3 * i + 1))
    else TwoChoice.hp1 (m (3 * i + 1))))).val

def hm (d j : ℕ) (O : Oracle w) (m : Mem w) : ℕ → Mem w
  | 0 => m
  | i + 1 => Function.update (Function.update (hm d j O m i) (CkWin.cl d (2 * i) 5) (hv j O m i 0))
      (CkWin.cl d (2 * i + 1) 5) (hv j O m i 1)

theorem hm_low (d j : ℕ) (O : Oracle w) (m : Mem w) : ∀ i a, a < d → hm d j O m i a = m a
  | 0, _, _ => rfl
  | i + 1, a, ha => by
    simp only [hm]
    rw [Function.update_of_ne (by unfold CkWin.cl; omega),
      Function.update_of_ne (by unfold CkWin.cl; omega), hm_low d j O m i a ha]

def hTr (d i : ℕ) : Trace := [(false, 3 * i + 1), (true, CkWin.cl d (2 * i) 5),
  (true, CkWin.cl d (2 * i + 1) 5)]

section hash2

variable (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) (hw : 3 ≤ w)
include hw

theorem hash_iter (hn : n < 2 ^ w) (hd : 3 * n ≤ d) (O : Oracle w) (m : Mem w) (i : ℕ)
    (hi : i < n) :
    DetExec (cM Ly n d j cB cE) O (hS i) (hm d j O m i) (hS (i + 1)) (hm d j O m (i + 1))
      (hTr d i) 5 := by
  have v1 : (Word.ofNat w 1).val = 1 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have v2 : (Word.ofNat w 2).val = 2 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have v3 : (Word.ofNat w 3).val = 3 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have vi : (Word.ofNat w i).val = i := ScanHT2.ofNat_val (by omega)
  have z0 : (Word.zero w).val = 0 := rfl
  set v := hm d j O m i (3 * i + 1) with hvdef
  have hv' : v = m (3 * i + 1) := hm_low d j O m i _ (by omega)
  set r0 : Rg w := hS i
  set r1 := Function.update (Function.update r0 hk v) hph (Word.ofNat w 1)
  set x0 := O (TwoChoice.hp0 v)
  set r2 := Function.update (Function.update r1 hb0 (Word.ofNat w (red w j x0).val)) hph
    (Word.ofNat w 2)
  set x1 := O (TwoChoice.hp1 v)
  set r3 := Function.update (Function.update r2 hb1 (Word.ofNat w (red w j x1).val)) hph
    (Word.ofNat w 3)
  set r4 := Function.update r3 hph (Word.ofNat w 4)
  have low : ∀ r : Rg w, r = r0 ∨ r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 →
      r 0 = Word.zero w ∧ r 2 = Word.zero w ∧ (r hc).val = i := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      simp [r0, r1, r2, r3, r4, hS, zR, hph, hc, hk, hb0, hb1, Function.update_apply, vi]
  have st : ∀ r : Rg w, r = r0 ∨ r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 →
      (cM Ly n d j cB cE).step r = hstep n d j r := fun r hr =>
    step_hash Ly n d j cB cE hw r (low r hr).1 (low r hr).2.1
  have s0 : (cM Ly n d j cB cE).step r0 = .read (3 * i + 1) (fun v => Function.update
      (Function.update r0 hk v) hph (Word.ofNat w 1)) := by
    rw [st r0 (Or.inl rfl)]; unfold hstep
    have : (r0 hph).val = 0 := by
      simp only [r0, hS]; rw [Function.update_of_ne (by decide)]; rfl
    rw [if_pos this, (low r0 (Or.inl rfl)).2.2, if_pos hi]
  have s1 : (cM Ly n d j cB cE).step r1 = .query (TwoChoice.hp0 v) (fun x => Function.update
      (Function.update r1 hb0 (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 2)) := by
    rw [st r1 (Or.inr (Or.inl rfl))]; unfold hstep
    have e : (r1 hph).val = 1 := by simp [r1, hph, hk, Function.update_apply, v1]
    have ek : r1 hk = v := by simp [r1, hph, hk, Function.update_apply]
    rw [if_neg (by omega), if_pos e, ek]
  have s2 : (cM Ly n d j cB cE).step r2 = .query (TwoChoice.hp1 v) (fun x => Function.update
      (Function.update r2 hb1 (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 3)) := by
    rw [st r2 (Or.inr (Or.inr (Or.inl rfl)))]; unfold hstep
    have e : (r2 hph).val = 2 := by simp [r2, hph, hb0, Function.update_apply, v2]
    have ek : r2 hk = v := by simp [r2, r1, hph, hk, hb0, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_pos e, ek]
  have s3 : (cM Ly n d j cB cE).step r3 = .write (CkWin.cl d (2 * i) 5) (hv j O m i 0) r4 := by
    rw [st r3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; unfold hstep
    have e : (r3 hph).val = 3 := by simp [r3, hph, hb1, Function.update_apply, v3]
    have eb : r3 hb0 = hv j O m i 0 := by
      simp [r3, r2, hph, hb1, hb0, Function.update_apply, hv, x0, hv']
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e,
      (low r3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2, eb]
  have s4 : (cM Ly n d j cB cE).step r4 = .write (CkWin.cl d (2 * i + 1) 5) (hv j O m i 1)
      (hS (i + 1)) := by
    rw [st r4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; unfold hstep
    have e : (r4 hph).val = 4 := by
      simp only [r4, Function.update_self]; exact ScanHT2.ofNat_val (p8 hw (by norm_num))
    have eb : r4 hb1 = hv j O m i 1 := by
      simp [r4, r3, hph, hb1, Function.update_apply, hv, x1, hv']
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      (low r4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).2.2, eb]
  have ex := DetExec.read s0 (DetExec.query s1 (DetExec.query s2 (DetExec.write s3
    (DetExec.write s4 (DetExec.refl (M := cM Ly n d j cB cE) (O := O) (hS (i + 1))
      (Function.update (Function.update (hm d j O m i) (CkWin.cl d (2 * i) 5) (hv j O m i 0))
        (CkWin.cl d (2 * i + 1) 5) (hv j O m i 1)))))))
  exact ex.cast rfl rfl

end hash2

theorem hS_zero : hS (w := w) 0 = zR := by
  funext i; simp only [hS, zR, Function.update_apply]; split_ifs <;> simp [zero_eq_ofNat]

theorem setIn_build : setIn (fun _ => Word.zero w) (buildCmd (w := w)) = (zR : Rg w) := by
  funext i; simp only [setIn, buildCmd, zR]; split_ifs <;> rfl

/-- A wrapped embedded circuit, started in a state with low registers `r0`, runs as the
embedding and then cleans up. -/
theorem wrap_exec (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) (hw : 5 ≤ w)
    (c : Circ w) (r : Rg w) (hsel : ∀ r1 : Rg w, Low r r1 →
      (cM Ly n d j cB cE).step r1 = wrapOp r1 ((embed c).step r1))
    (hdet : c.Deterministic) (har : OblivCircuit.Circuit.MaxArity c 8)
    (hlen : c.length < 2 ^ w * 2 ^ w) (O : Oracle w) (m : Mem w) (hG : idx r = 0) (hJ : (r iJ).val = 0) :
    ∃ r', DetExec (cM Ly n d j cB cE) O r m (cleanup r') (OptCompactLib.runD c m) (circTrace c)
      (2 * OblivCircuit.Circuit.cost c + c.length + 1) ∧
      (cM Ly n d j cB cE).step (cleanup r') = .halt ∧ Low r r' ∧ (∀ i, Kept 8 i → r' i = r i) := by
  have h16 : ∀ g ∈ c, 2 * g.k < 2 ^ w := fun g hg => by
    have := har g hg
    have : 32 ≤ 2 ^ w := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  obtain ⟨r', -, hK, hex, hh⟩ := run_embed c O hlen 8 (by norm_num) har h16 r m hG hJ
  rw [OptCompactLib.run_eq_runD c hdet] at hex
  obtain ⟨hex2, hlow⟩ := transfer (M2 := cM Ly n d j cB cE) (Low r)
    (fun r1 hr1 hne => by
      rw [hsel r1 hr1, wrapOp_ne _ _ hne])
    (fun r1 hr1 => by
      have := embed_low c har r r1 hr1
      exact this) hex (fun _ _ => rfl)
  have hs : (cM Ly n d j cB cE).step r' = .sample 1 Nat.one_pos (fun _ => cleanup r') := by
    rw [hsel r' hlow, hh]
    rfl
  refine ⟨r', (hex2.trans (DetExec.skip hs (DetExec.refl _ _))).cast (by simp) (by ring), ?_,
    hlow, hK⟩
  have : cleanup r' 2 = two w := by simp [cleanup]
  simp only [cM, this, if_true]

section sel

variable (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) (hw : 3 ≤ w)
include hw

theorem sel_B (r : Rg w) (h0 : r 0 = CLook4.three w) (h2 : r 2 ≠ two w) :
    (cM Ly n d j cB cE).step r = wrapOp r ((embed cB).step r) := by
  have e1 : CLook4.three w ≠ one w := wne (p8 hw (by norm_num)) (p8 hw (by norm_num)) (by norm_num)
  have e2 : CLook4.three w ≠ two w := wne (p8 hw (by norm_num)) (p8 hw (by norm_num)) (by norm_num)
  simp only [cM, if_neg h2, h0, if_neg e1, if_neg e2, if_true]

theorem sel_E (r : Rg w) (h0 : r 0 = two w) (h2 : r 2 ≠ two w) :
    (cM Ly n d j cB cE).step r = wrapOp r ((embed cE).step r) := by
  have e1 : two w ≠ one w := wne (p8 hw (by norm_num)) (p8 hw (by norm_num)) (by norm_num)
  simp only [cM, if_neg h2, h0, if_neg e1, if_true]

theorem sel_L (r : Rg w) (h0 : r 0 = one w) (h2 : r 2 ≠ two w) :
    (cM Ly n d j cB cE).step r = CLook4.lstep Ly r := by
  simp only [cM, if_neg h2, h0, if_true]

theorem sel_H (r : Rg w) (h2 : r 2 = two w) : (cM Ly n d j cB cE).step r = .halt := by
  simp only [cM, h2, if_true]

end sel

def RegOK (r : Rg w) : Prop :=
  r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w ∧ r iGh = Word.zero w ∧
    r iJ = Word.zero w ∧ r iG = Word.zero w

theorem regOK_cleanup (r : Rg w) : RegOK (cleanup r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cleanup, iP, iI, iF, iGh, iJ, iG]

def hashTr (n d : ℕ) : Trace := (List.range n).flatMap (hTr d)

theorem build_exec (Ly : CLook4.Lay) (n d j : ℕ) (cB cE : Circ w) (hw : 5 ≤ w)
    (hn : n < 2 ^ w) (hd : 3 * n ≤ d) (hdet : cB.Deterministic)
    (har : OblivCircuit.Circuit.MaxArity cB 8) (hlen : cB.length < 2 ^ w * 2 ^ w)
    (O : Oracle w) (m : Mem w) :
    ∃ r', DetExec (cM Ly n d j cB cE) O zR m (cleanup r')
      (OptCompactLib.runD cB (hm d j O m n)) (hashTr n d ++ circTrace cB)
      (n * 5 + 1 + (2 * OblivCircuit.Circuit.cost cB + cB.length + 1)) ∧
      (cM Ly n d j cB cE).step (cleanup r') = .halt ∧ RegOK (cleanup r') := by
  have hw3 : 3 ≤ w := by omega
  have e1 := DetExec.iter (M := cM Ly n d j cB cE) (O := O) hS (hm d j O m) (hTr d) 5 n
    (fun i hi => hash_iter Ly n d j cB cE hw3 hn hd O m i hi)
  rw [hS_zero] at e1
  set rE := Function.update (hS (w := w) n) 0 (CLook4.three w)
  have hz : ∀ x : Fin (960 + 3), x ≠ hc → hS (w := w) n x = Word.zero w := fun x hx => by
    simp only [hS]; rw [Function.update_of_ne hx]; rfl
  have s1 : (cM Ly n d j cB cE).step (hS n) = .sample 1 Nat.one_pos (fun _ => rE) := by
    rw [step_hash Ly n d j cB cE hw3 _ (hz 0 (by decide)) (hz 2 (by decide))]
    unfold hstep
    have a1 : (hS (w := w) n hph).val = 0 := by rw [hz hph (by decide)]; rfl
    have a2 : (hS (w := w) n hc).val = n := by
      simp only [hS, Function.update_self]; exact ScanHT2.ofNat_val hn
    rw [if_pos a1, a2, if_neg (lt_irrefl n)]
  have rE0 : rE 0 = CLook4.three w := by simp [rE]
  have rE2 : rE 2 = Word.zero w := by
    simp only [rE]; rw [Function.update_of_ne (by decide)]; exact hz 2 (by decide)
  have hlowE : ∀ r1 : Rg w, Low rE r1 →
      (cM Ly n d j cB cE).step r1 = wrapOp r1 ((embed cB).step r1) := by
    intro r1 hr1
    apply sel_B Ly n d j cB cE hw3
    · rw [hr1 0 (by decide), rE0]
    · rw [hr1 2 (by decide), rE2]; exact zero_ne hw3 2 (by norm_num) (by norm_num)
  have hG : idx rE = 0 := by
    simp only [idx, rE]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hz _ (by decide),
      hz _ (by decide)]
    simp [Word.zero]
  have hJ : (rE iJ).val = 0 := by
    simp only [rE]; rw [Function.update_of_ne (by decide), hz _ (by decide)]; rfl
  obtain ⟨r', hex, hh, -, -⟩ := wrap_exec Ly n d j cB cE hw cB rE hlowE hdet har hlen O
    (hm d j O m n) hG hJ
  refine ⟨r', ((e1.trans (DetExec.skip s1 (DetExec.refl _ _))).trans hex).cast (by
    simp [hashTr]) (by ring), hh, regOK_cleanup r'⟩

end OblivRAMLib2.CkxMach

end


-- ===== Solutions.OblivRAMLib2.CkxM1 =====
section

/-! # OblivRAMLib2.CkxM1 — the large-regime machine `cX`: dispatcher, generic phase lemmas

Phases by register `0` (register `2 = 2` halts): `1` lookup, `2` extract (circuit `cE`),
`3` build circuit `cB1` (then phase `4`), `4` read the active count, `5` sampler loop,
`6` build circuit `cB2` (then halt), `0` hash loop (then phase `3`).

* `run_prefix`: a deterministic prefix prepends its trace to any later run.
* `wrapG_exec`: a wrapped embedded circuit followed by a register update `A`.
* `hash_iterG`: the hash loop for any machine that runs `hstep` in phase `0`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach

variable {w K : ℕ}

theorem run_prefix {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (f + k) r m =
      (M.run O f r' m').map (Option.map fun x => (x.1, x.2.1, t ++ x.2.2)) := by
  induction h with
  | refl r m =>
    intro f
    simp only [add_zero, List.nil_append]
    have : (Option.map fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]

/-! ### Constants and the machine -/

def wd (w a : ℕ) : Word w := Word.ofNat w a

/-- Sampler registers. -/
def sc : Fin (960 + 3) := 25
def sk : Fin (960 + 3) := 26
def sph : Fin (960 + 3) := 27
def sb : Fin (960 + 3) := 28

def wrapG (A : Rg w → Rg w) (r : Rg w) : Op w 960 → Op w 960
  | .halt => .sample 1 Nat.one_pos (fun _ => A r)
  | op => op

theorem wrapG_ne (A : Rg w → Rg w) (r : Rg w) (op : Op w 960) (h : op ≠ .halt) :
    wrapG A r op = op := by
  cases op <;> first | rfl | exact absurd rfl h

/-- After `cB1`: clear the gate counters, go to phase `4`. -/
def toCnt (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 4 else if i = iGh ∨ i = iJ ∨ i = iG then Word.zero w else r i

/-- Phase `4`: read the active count. -/
def cntOp (aC : ℕ) (r : Rg w) : Op w 960 :=
  .read aC (fun v => fun i => if i = 0 then wd w 5 else if i = sc then v else if i = sk then
    Word.zero w else if i = sph then Word.zero w else if i = sb then Word.zero w else r i)

/-- Leave the sampler: phase `6`, clear the sampler's count and bit registers. -/
def toB2 (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 6 else if i = sc ∨ i = sb then Word.zero w else r i

def bitW (b : Bool) : Word w := OblivRAMLib.CExt.wN w (if b then 1 else 0)

/-- Phase `5`: slot `k = r sk` of `m`, remaining count `c = r sc`. -/
def sampOp (m bA : ℕ) (r : Rg w) : Op w 960 :=
  if hk : (r sk).val < m then
    if (r sph).val = 0 then
      .sample (m - (r sk).val) (by omega) (fun x =>
        Function.update (Function.update (Function.update r sb (bitW (decide (x.val < (r sc).val))))
          sc (wd w ((r sc).val - (if x.val < (r sc).val then 1 else 0)))) sph (wd w 1))
    else .write (bA + (r sk).val) (r sb)
      (Function.update (Function.update r sk (wd w ((r sk).val + 1))) sph (Word.zero w))
  else .sample 1 Nat.one_pos (fun _ => toB2 r)

/-- Halting registers: stage marker `four`, scratch and gate counters cleared. -/
def cleanX (r : Rg w) : Rg w := fun i =>
  if i = 2 then CLook4.four w
  else if i = iP ∨ i = iI ∨ i = iF ∨ i = iGh ∨ i = iJ ∨ i = iG then Word.zero w else r i

/-- Lookup command `(1, k, 2)` (key in the exported stash): run as `(1, k, 1)`. -/
def normL (r : Rg w) : Rg w := Function.update r 2 (one w)

def cX (Ly : CLook4.Lay) (n d j m aC bA : ℕ) (cB1 cB2 cE : Circ w) : Machine w 960 where
  step r := if r 2 = CLook4.four w then .halt
    else if r 0 = one w then
      (if r 2 = two w then .sample 1 Nat.one_pos (fun _ => normL r) else CLook4.lstep Ly r)
    else if r 0 = two w then wrapG cleanX r ((embed cE).step r)
    else if r 0 = CLook4.three w then wrapG toCnt r ((embed cB1).step r)
    else if r 0 = wd w 4 then cntOp aC r
    else if r 0 = wd w 5 then sampOp m bA r
    else if r 0 = wd w 6 then wrapG cleanX r ((embed cB2).step r)
    else hstep n d j r

section sel

variable (Ly : CLook4.Lay) (n d j m aC bA : ℕ) (cB1 cB2 cE : Circ w) (hw : 3 ≤ w)
include hw

theorem wd_ne {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a ≠ b) : wd w a ≠ wd w b :=
  wne (p8 hw ha) (p8 hw hb) h

theorem selX_H (r : Rg w) (h2 : r 2 = CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = .halt := by
  simp only [cX, h2, if_true]

theorem selX_L (r : Rg w) (h0 : r 0 = one w) (h2 : r 2 ≠ CLook4.four w) (h2' : r 2 ≠ two w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = CLook4.lstep Ly r := by
  simp only [cX, if_neg h2, h0, if_true, if_neg h2']

theorem selX_N (r : Rg w) (h0 : r 0 = one w) (h2 : r 2 = two w) (h4 : 4 < 2 ^ w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = .sample 1 Nat.one_pos (fun _ => normL r) := by
  have e : two w ≠ CLook4.four w := wne (p8 hw (by norm_num)) h4 (by norm_num)
  simp only [cX, h2, if_neg e, h0, if_true]

theorem selX_E (r : Rg w) (h0 : r 0 = two w) (h2 : r 2 ≠ CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = wrapG cleanX r ((embed cE).step r) := by
  have e1 : two w ≠ one w := wd_ne hw (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  simp only [cX, if_neg h2, h0, if_neg e1, if_true]

theorem selX_B1 (r : Rg w) (h0 : r 0 = CLook4.three w) (h2 : r 2 ≠ CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = wrapG toCnt r ((embed cB1).step r) := by
  have e1 : CLook4.three w ≠ one w := wd_ne hw (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : CLook4.three w ≠ two w := wd_ne hw (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [cX, if_neg h2, h0, if_neg e1, if_neg e2, if_true]

theorem selX_4 (r : Rg w) (h0 : r 0 = wd w 4) (h2 : r 2 ≠ CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = cntOp aC r := by
  have e1 : wd w 4 ≠ one w := wd_ne hw (a := 4) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 4 ≠ two w := wd_ne hw (a := 4) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 4 ≠ CLook4.three w := wd_ne hw (a := 4) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  simp only [cX, if_neg h2, h0, if_neg e1, if_neg e2, if_neg e3, if_true]

theorem selX_5 (r : Rg w) (h0 : r 0 = wd w 5) (h2 : r 2 ≠ CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = sampOp m bA r := by
  have e1 : wd w 5 ≠ one w := wd_ne hw (a := 5) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 5 ≠ two w := wd_ne hw (a := 5) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 5 ≠ CLook4.three w := wd_ne hw (a := 5) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have e4 : wd w 5 ≠ wd w 4 := wd_ne hw (by norm_num) (by norm_num) (by norm_num)
  simp only [cX, if_neg h2, h0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_true]

theorem selX_6 (r : Rg w) (h0 : r 0 = wd w 6) (h2 : r 2 ≠ CLook4.four w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = wrapG cleanX r ((embed cB2).step r) := by
  have e1 : wd w 6 ≠ one w := wd_ne hw (a := 6) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 6 ≠ two w := wd_ne hw (a := 6) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 6 ≠ CLook4.three w := wd_ne hw (a := 6) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have e4 : wd w 6 ≠ wd w 4 := wd_ne hw (by norm_num) (by norm_num) (by norm_num)
  have e5 : wd w 6 ≠ wd w 5 := wd_ne hw (by norm_num) (by norm_num) (by norm_num)
  simp only [cX, if_neg h2, h0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_true]

theorem selX_hash (r : Rg w) (h0 : r 0 = Word.zero w) (h2 : r 2 = Word.zero w) (h4 : 4 < 2 ^ w) :
    (cX Ly n d j m aC bA cB1 cB2 cE).step r = hstep n d j r := by
  have z : ∀ a, 0 < a → a < 8 → Word.zero w ≠ wd w a := fun a ha ha8 => zero_ne hw a ha ha8
  have e4 : Word.zero w ≠ CLook4.four w := (CLook4.four_ne_zero h4).symm
  have e1 : Word.zero w ≠ one w := z 1 (by norm_num) (by norm_num)
  have e2 : Word.zero w ≠ two w := z 2 (by norm_num) (by norm_num)
  have e3 : Word.zero w ≠ CLook4.three w := z 3 (by norm_num) (by norm_num)
  simp only [cX, h0, h2, if_neg e4, if_neg e1, if_neg e2, if_neg e3,
    if_neg (z 4 (by norm_num) (by norm_num)), if_neg (z 5 (by norm_num) (by norm_num)),
    if_neg (z 6 (by norm_num) (by norm_num))]

end sel

/-! ### Generic phase lemmas -/

/-- A wrapped embedded circuit followed by the register update `A`. -/
theorem wrapG_exec (M : Machine w 960) (A : Rg w → Rg w) (hw : 5 ≤ w)
    (c : Circ w) (r : Rg w) (hsel : ∀ r1 : Rg w, Low r r1 →
      M.step r1 = wrapG A r1 ((embed c).step r1))
    (hdet : c.Deterministic) (har : OblivCircuit.Circuit.MaxArity c 8)
    (hlen : c.length < 2 ^ w * 2 ^ w) (O : Oracle w) (m : Mem w) (hG : idx r = 0)
    (hJ : (r iJ).val = 0) :
    ∃ r', DetExec M O r m (A r') (OptCompactLib.runD c m) (circTrace c)
      (2 * OblivCircuit.Circuit.cost c + c.length + 1) ∧ Low r r' ∧
      (∀ i, Kept 8 i → r' i = r i) := by
  have h16 : ∀ g ∈ c, 2 * g.k < 2 ^ w := fun g hg => by
    have := har g hg
    have : 32 ≤ 2 ^ w := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  obtain ⟨r', -, hK, hex, hh⟩ := run_embed c O hlen 8 (by norm_num) har h16 r m hG hJ
  rw [OptCompactLib.run_eq_runD c hdet] at hex
  obtain ⟨hex2, hlow⟩ := transfer (M2 := M) (Low r)
    (fun r1 hr1 hne => by rw [hsel r1 hr1, wrapG_ne _ _ _ hne])
    (fun r1 hr1 => embed_low c har r r1 hr1) hex (fun _ _ => rfl)
  have hs : M.step r' = .sample 1 Nat.one_pos (fun _ => A r') := by
    rw [hsel r' hlow, hh]; rfl
  exact ⟨r', (hex2.trans (DetExec.skip hs (DetExec.refl _ _))).cast (by simp) (by ring), hlow, hK⟩

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.SecXComb =====
section

/-! # OblivRAMLib2.SecXComb — the exported stash is uniformly arranged

* `seqSub m c`: the sequential sampler (slot by slot, choose the slot with probability
  `remaining / slots left`); `seqSub_apply`: it is uniform over bit lists with `c` ones.
* `spreadL bits xs`: put the elements `xs` (in order) into the chosen slots.
* `real_eq_ideal`: spreading a uniformly ordered enumeration of `St` over the sampler gives the
  law of `canon St ∘ σ₁` for a uniform permutation `σ₁` of the slots. -/

set_option autoImplicit false

namespace OblivRAMLib2.SecXComb

/-! ## PMF helpers -/

theorem pmf_eq_of_const {α : Type*} [Fintype α] (P : α → Prop) (p q : PMF α)
    (hp1 : ∀ a b, P a → P b → p a = p b) (hp0 : ∀ a, ¬ P a → p a = 0)
    (hq1 : ∀ a b, P a → P b → q a = q b) (hq0 : ∀ a, ¬ P a → q a = 0) : p = q := by
  classical
  by_cases hex : ∃ a0, P a0
  · obtain ⟨a0, ha0⟩ := hex
    have sp : ∑ a, p a = ((Finset.univ.filter P).card : ENNReal) * p a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hp1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hp0 a (Finset.mem_filter.mp ha).2)]
      simp
    have sq : ∑ a, q a = ((Finset.univ.filter P).card : ENNReal) * q a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hq1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hq0 a (Finset.mem_filter.mp ha).2)]
      simp
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    have q1 : ∑ a, q a = 1 := by have := q.tsum_coe; rwa [tsum_fintype] at this
    have hc0 : ((Finset.univ.filter P).card : ENNReal) ≠ 0 := by
      have : a0 ∈ Finset.univ.filter P := by simp [ha0]
      exact_mod_cast (Finset.card_pos.mpr ⟨a0, this⟩).ne'
    have hct : ((Finset.univ.filter P).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have e : p a0 = q a0 := by
      have := (sp.symm.trans p1).trans (sq.symm.trans q1).symm
      exact (ENNReal.mul_right_inj hc0 hct).mp this
    ext a
    by_cases ha : P a
    · rw [hp1 a a0 ha ha0, hq1 a a0 ha ha0, e]
    · rw [hp0 a ha, hq0 a ha]
  · push Not at hex
    exfalso
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_eq_zero (fun a _ => hp0 a (hex a))] at p1
    exact zero_ne_one p1

theorem map_apply_inj {α β : Type*} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hf.ne hb, Ne.symm (hf.ne hb)]

theorem map_apply_not_range {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (hb : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.mpr fun a => by simp [Ne.symm (hb a)]

theorem uniform_map_inj_apply {α β : Type*} [Fintype α] [Nonempty α] (f : α → β)
    (hf : Function.Injective f) (a : α) :
    ((PMF.uniformOfFintype α).map f) (f a) = ((Fintype.card α : ENNReal))⁻¹ := by
  rw [map_apply_inj _ f hf, PMF.uniformOfFintype_apply]

/-! ## The sequential sampler -/

noncomputable def seqSub : ℕ → ℕ → PMF (List Bool)
  | 0, _ => PMF.pure []
  | m + 1, c => (PMF.uniformOfFintype (Fin (m + 1))).bind fun x =>
      (seqSub m (if x.val < c then c - 1 else c)).map (fun l => decide (x.val < c) :: l)

def VL (m c : ℕ) (l : List Bool) : Prop := l.length = m ∧ l.count true = c

theorem map_cons_apply {α : Type*} [DecidableEq α] (p : PMF (List α)) (a b : α) (l : List α) :
    (p.map (fun l => a :: l)) (b :: l) = if a = b then p l else 0 := by
  split_ifs with h
  · subst h; exact map_apply_inj p _ (fun x y hxy => List.cons_injective hxy) l
  · exact map_apply_not_range _ _ _ (fun l' e => h (List.cons.inj e).1)

theorem map_cons_nil {α : Type*} (p : PMF (List α)) (a : α) :
    (p.map (fun l => a :: l)) [] = 0 :=
  map_apply_not_range _ _ _ (fun l' e => List.cons_ne_nil _ _ e)

theorem card_lt (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => x.val < c).card = c := by
  rw [Fin.card_filter_val_lt]; omega

theorem card_ge (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => ¬ x.val < c).card = m - c := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun x : Fin m => x.val < c)
  rw [card_lt m c hc] at this; simp only [Finset.card_univ, Fintype.card_fin] at this; omega

instance (m c : ℕ) (l : List Bool) : Decidable (VL m c l) := by unfold VL; infer_instance

theorem ennreal_key (a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : d * a = b * c) : (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ = (d : ENNReal)⁻¹ := by
  have hc : c ≠ 0 := by
    rintro rfl; simp at h; omega
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have h' : (d : ENNReal) * a = b * c := by exact_mod_cast h
  calc (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ * d
      = ((d : ENNReal) * a) * ((b : ENNReal)⁻¹ * (c : ENNReal)⁻¹) := by ring
    _ = ((b : ENNReal) * (b : ENNReal)⁻¹) * ((c : ENNReal) * (c : ENNReal)⁻¹) := by rw [h']; ring
    _ = 1 := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hb) (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _), one_mul]

theorem seqSub_apply : ∀ (m c : ℕ), c ≤ m → ∀ l : List Bool,
    seqSub m c l = if VL m c l then ((m.choose c : ENNReal))⁻¹ else 0 := by
  intro m
  induction m with
  | zero =>
    intro c hc l
    obtain rfl : c = 0 := by omega
    cases l with
    | nil => simp [seqSub, VL]
    | cons b l => simp [seqSub, VL]
  | succ m ih =>
    intro c hc l
    cases l with
    | nil =>
      simp only [seqSub, PMF.bind_apply, map_cons_nil, mul_zero, tsum_zero]
      simp [VL]
    | cons b l =>
      simp only [seqSub, PMF.bind_apply, map_cons_apply, PMF.uniformOfFintype_apply,
        Fintype.card_fin, tsum_fintype]
      cases b with
      | true =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = true then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if x.val < c then seqSub m (c - 1) l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_lt (m + 1) c hc, nsmul_eq_mul]
        by_cases hc0 : c = 0
        · subst hc0; simp [VL]
        rw [ih (c - 1) (by omega)]
        by_cases hv : VL m (c - 1) l
        · have hv' : VL (m + 1) c (true :: l) := by
            obtain ⟨h1, h2⟩ := hv; refine ⟨by simp [h1], ?_⟩
            rw [List.count_cons_self]; omega
          rw [if_pos hv, if_pos hv']
          have key := Nat.add_one_mul_choose_eq m (c - 1)
          rw [show c - 1 + 1 = c from by omega] at key
          rw [← mul_assoc]
          push_cast
          have := ennreal_key c (m + 1) (m.choose (c - 1)) ((m + 1).choose c) hc0 (by omega)
            (Nat.choose_pos (by omega)).ne' (by rw [mul_comm]; linarith [key])
          push_cast at this
          exact this
        · have hv' : ¬ VL (m + 1) c (true :: l) := by
            rintro ⟨h1, h2⟩; apply hv
            refine ⟨by simpa using h1, ?_⟩
            rw [List.count_cons_self] at h2; omega
          rw [if_neg hv, if_neg hv']; simp
      | false =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = false then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if ¬ x.val < c then seqSub m c l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_ge (m + 1) c hc, nsmul_eq_mul]
        by_cases hcm : c = m + 1
        · subst hcm
          have : ¬ VL (m + 1) (m + 1) (false :: l) := by
            rintro ⟨h1, h2⟩
            have := List.count_le_length (a := true) (l := l)
            simp at h1 h2; omega
          simp [this]
        rw [ih c (by omega)]
        by_cases hv : VL m c l
        · have hv' : VL (m + 1) c (false :: l) := by
            obtain ⟨h1, h2⟩ := hv; exact ⟨by simp [h1], by simpa using h2⟩
          rw [if_pos hv, if_pos hv']
          have key := Nat.choose_mul_succ_eq m c
          rw [← mul_assoc]
          have := ennreal_key (m + 1 - c) (m + 1) (m.choose c) ((m + 1).choose c) (by omega)
            (by omega) (Nat.choose_pos (by omega)).ne' (by rw [← key]; ring)
          push_cast at this ⊢
          exact this
        · have hv' : ¬ VL (m + 1) c (false :: l) := by
            rintro ⟨h1, h2⟩; exact hv ⟨by simpa using h1, by simpa using h2⟩
          rw [if_neg hv, if_neg hv']; simp

end OblivRAMLib2.SecXComb

end


-- ===== Solutions.OblivRAMLib2.CkxM2 =====
section

/-! # OblivRAMLib2.CkxM2 — generic hash loop and the sampler loop of `cX` -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach

variable {w : ℕ}

section hash2

variable (n d j : ℕ) (hw : 3 ≤ w)
include hw

theorem hash_iterG (M : Machine w 960) (hsel : ∀ r : Rg w, r 0 = Word.zero w → r 2 = Word.zero w → M.step r = hstep n d j r) (hn : n < 2 ^ w) (hd : 3 * n ≤ d) (O : Oracle w) (m : Mem w) (i : ℕ)
    (hi : i < n) :
    DetExec M O (hS i) (hm d j O m i) (hS (i + 1)) (hm d j O m (i + 1))
      (hTr d i) 5 := by
  have v1 : (Word.ofNat w 1).val = 1 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have v2 : (Word.ofNat w 2).val = 2 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have v3 : (Word.ofNat w 3).val = 3 := ScanHT2.ofNat_val (p8 hw (by norm_num))
  have vi : (Word.ofNat w i).val = i := ScanHT2.ofNat_val (by omega)
  have z0 : (Word.zero w).val = 0 := rfl
  set v := hm d j O m i (3 * i + 1) with hvdef
  have hv' : v = m (3 * i + 1) := hm_low d j O m i _ (by omega)
  set r0 : Rg w := hS i
  set r1 := Function.update (Function.update r0 hk v) hph (Word.ofNat w 1)
  set x0 := O (TwoChoice.hp0 v)
  set r2 := Function.update (Function.update r1 hb0 (Word.ofNat w (red w j x0).val)) hph
    (Word.ofNat w 2)
  set x1 := O (TwoChoice.hp1 v)
  set r3 := Function.update (Function.update r2 hb1 (Word.ofNat w (red w j x1).val)) hph
    (Word.ofNat w 3)
  set r4 := Function.update r3 hph (Word.ofNat w 4)
  have low : ∀ r : Rg w, r = r0 ∨ r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 →
      r 0 = Word.zero w ∧ r 2 = Word.zero w ∧ (r hc).val = i := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      simp [r0, r1, r2, r3, r4, hS, zR, hph, hc, hk, hb0, hb1, Function.update_apply, vi]
  have st : ∀ r : Rg w, r = r0 ∨ r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 →
      M.step r = hstep n d j r := fun r hr =>
    hsel r (low r hr).1 (low r hr).2.1
  have s0 : M.step r0 = .read (3 * i + 1) (fun v => Function.update
      (Function.update r0 hk v) hph (Word.ofNat w 1)) := by
    rw [st r0 (Or.inl rfl)]; unfold hstep
    have : (r0 hph).val = 0 := by
      simp only [r0, hS]; rw [Function.update_of_ne (by decide)]; rfl
    rw [if_pos this, (low r0 (Or.inl rfl)).2.2, if_pos hi]
  have s1 : M.step r1 = .query (TwoChoice.hp0 v) (fun x => Function.update
      (Function.update r1 hb0 (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 2)) := by
    rw [st r1 (Or.inr (Or.inl rfl))]; unfold hstep
    have e : (r1 hph).val = 1 := by simp [r1, hph, hk, Function.update_apply, v1]
    have ek : r1 hk = v := by simp [r1, hph, hk, Function.update_apply]
    rw [if_neg (by omega), if_pos e, ek]
  have s2 : M.step r2 = .query (TwoChoice.hp1 v) (fun x => Function.update
      (Function.update r2 hb1 (Word.ofNat w (red w j x).val)) hph (Word.ofNat w 3)) := by
    rw [st r2 (Or.inr (Or.inr (Or.inl rfl)))]; unfold hstep
    have e : (r2 hph).val = 2 := by simp [r2, hph, hb0, Function.update_apply, v2]
    have ek : r2 hk = v := by simp [r2, r1, hph, hk, hb0, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_pos e, ek]
  have s3 : M.step r3 = .write (CkWin.cl d (2 * i) 5) (hv j O m i 0) r4 := by
    rw [st r3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; unfold hstep
    have e : (r3 hph).val = 3 := by simp [r3, hph, hb1, Function.update_apply, v3]
    have eb : r3 hb0 = hv j O m i 0 := by
      simp [r3, r2, hph, hb1, hb0, Function.update_apply, hv, x0, hv']
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e,
      (low r3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2, eb]
  have s4 : M.step r4 = .write (CkWin.cl d (2 * i + 1) 5) (hv j O m i 1)
      (hS (i + 1)) := by
    rw [st r4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; unfold hstep
    have e : (r4 hph).val = 4 := by
      simp only [r4, Function.update_self]; exact ScanHT2.ofNat_val (p8 hw (by norm_num))
    have eb : r4 hb1 = hv j O m i 1 := by
      simp [r4, r3, hph, hb1, Function.update_apply, hv, x1, hv']
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      (low r4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).2.2, eb]
  have ex := DetExec.read s0 (DetExec.query s1 (DetExec.query s2 (DetExec.write s3
    (DetExec.write s4 (DetExec.refl (M := M) (O := O) (hS (i + 1))
      (Function.update (Function.update (hm d j O m i) (CkWin.cl d (2 * i) 5) (hv j O m i 0))
        (CkWin.cl d (2 * i + 1) 5) (hv j O m i 1)))))))
  exact ex.cast rfl rfl

end hash2

/-! ### The sampler loop -/

/-- Registers after the sampler: phase `6`, count and bit cleared, slot `m`. -/
def sE (m : ℕ) (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 6 else if i = sc ∨ i = sb then Word.zero w else if i = sk then wd w m
  else if i = sph then Word.zero w else r i

/-- Memory after the sampler wrote `bits` from slot `k` on. -/
def wB (bA : ℕ) : Mem w → ℕ → List Bool → Mem w
  | mem, _, [] => mem
  | mem, k, b :: l => wB bA (Function.update mem (bA + k) (bitW b)) (k + 1) l

def sTr (bA k j : ℕ) : Trace := (List.range j).map (fun i => (true, bA + k + i))

theorem sTr_succ (bA k j : ℕ) : sTr bA k (j + 1) = (true, bA + k) :: sTr bA (k + 1) j := by
  simp only [sTr, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1; apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; congr 1; omega

theorem uniform_bind_cast {α : Type*} {a b : ℕ} (h : a = b) {i1 : Nonempty (Fin a)} {i2 : Nonempty (Fin b)}
    (g : Fin a → PMF α) :
    (PMF.uniformOfFintype (Fin a)).bind g =
      (PMF.uniformOfFintype (Fin b)).bind (fun x => g (Fin.cast h.symm x)) := by
  subst h; rfl

theorem sE_congr (m : ℕ) (r r' : Rg w) (h : ∀ i, i ≠ sk → i ≠ sph → i ≠ sc → i ≠ sb → r' i = r i) :
    sE m r' = sE m r := by
  funext i; simp only [sE]
  by_cases a0 : i = 0; · simp [a0]
  by_cases a1 : i = sc ∨ i = sb; · simp [a0, a1]
  by_cases a2 : i = sk; · simp [a0, a1, a2]
  by_cases a3 : i = sph; · simp [a0, a1, a2, a3]
  simp only [a0, a1, a2, a3, if_false]
  push_neg at a1
  exact h i a2 a3 a1.1 a1.2

section samp

variable (Ly : CLook4.Lay) (n d j : ℕ) (m aC bA : ℕ) (cB1 cB2 cE : Circ w) (hw : 3 ≤ w)
include hw

theorem samp_loop (hmw : m < 2 ^ w) (O : Oracle w) (f : ℕ) : ∀ (J k c : ℕ) (r : Rg w) (mem : Mem w),
    k + J = m → r 0 = wd w 5 → r 2 ≠ CLook4.four w → (r sk).val = k → (r sph).val = 0 → (r sc).val = c →
    (cX Ly n d j m aC bA cB1 cB2 cE).run O (f + (2 * J + 1)) r mem =
      (seqSub J c).bind (fun bits => ((cX Ly n d j m aC bA cB1 cB2 cE).run O f (sE m r)
        (wB bA mem k bits)).map (Option.map fun x => (x.1, x.2.1, sTr bA k J ++ x.2.2))) := by
  intro J
  induction J with
  | zero =>
    intro k c r mem hkJ h0 h2 hk hph hc
    have hs : (cX Ly n d j m aC bA cB1 cB2 cE).step r = .sample 1 Nat.one_pos (fun _ => toB2 r) := by
      rw [selX_5 Ly n d j m aC bA cB1 cB2 cE hw r h0 h2]; unfold sampOp
      rw [dif_neg (by omega)]
    rw [show f + (2 * 0 + 1) = f + 1 by ring, Machine.run_succ_skip _ _ _ _ _ hs]
    have e : toB2 r = sE m r := by
      funext i; simp only [toB2, sE]
      by_cases a0 : i = 0; · simp [a0]
      by_cases a1 : i = sc ∨ i = sb; · simp [a0, a1]
      by_cases a2 : i = sk
      · subst a2; simp only [a0, a1, if_false, if_true]; apply Fin.ext
        rw [hk, show (wd w m).val = m from ScanHT2.ofNat_val hmw]; omega
      by_cases a3 : i = sph
      · subst a3; simp only [a0, a1, a2, if_false, if_true]; exact Fin.ext hph
      simp only [a0, a1, a2, a3, if_false]
    rw [e]
    simp only [seqSub, PMF.pure_bind, wB, sTr, List.range_zero, List.map_nil, List.nil_append]
    have : (Option.map fun x : Rg w × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | succ J ih =>
    intro k c r mem hkJ h0 h2 hk hph hc
    have hk1 : k + 1 < 2 ^ w := by omega
    have hc2 : c < 2 ^ w := hc ▸ (r sc).isLt
    have v1 : (wd w 1).val = 1 := ScanHT2.ofNat_val (p8 hw (by norm_num))
    have hlt : (r sk).val < m := by omega
    have hs : (cX Ly n d j m aC bA cB1 cB2 cE).step r = .sample (m - (r sk).val) (by omega)
        (fun x => Function.update (Function.update (Function.update r sb
          (bitW (decide (x.val < (r sc).val)))) sc
          (wd w ((r sc).val - (if x.val < (r sc).val then 1 else 0)))) sph (wd w 1)) := by
      rw [selX_5 Ly n d j m aC bA cB1 cB2 cE hw r h0 h2]; unfold sampOp
      rw [dif_pos hlt, if_pos hph]
    rw [show f + (2 * (J + 1) + 1) = (f + (2 * J + 2)) + 1 by ring, Machine.run_succ_sample _ _ _ _ _ hs]
    rw [uniform_bind_cast (i2 := ⟨⟨0, Nat.succ_pos J⟩⟩) (show m - (r sk).val = J + 1 by omega)]
    simp only [seqSub, PMF.bind_bind]
    congr 1; funext x
    simp only [Fin.val_cast, hc]
    set b := decide (x.val < c)
    set c' := if x.val < c then c - 1 else c
    set r1 := Function.update (Function.update (Function.update r sb (bitW b)) sc
      (wd w (c - (if x.val < c then 1 else 0)))) sph (wd w 1)
    set r2 := Function.update (Function.update r1 sk (wd w (k + 1))) sph (Word.zero w)
    have n0 : ∀ i : Fin (960 + 3), i.val < 3 → i ≠ sk ∧ i ≠ sph ∧ i ≠ sc ∧ i ≠ sb := by
      intro i hi; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp [sk, sph, sc, sb] at hi
    have r1lo : ∀ i : Fin (960 + 3), i.val < 3 → r1 i = r i := by
      intro i hi; obtain ⟨_, b2, b3, b4⟩ := n0 i hi
      simp only [r1]; rw [Function.update_of_ne b2, Function.update_of_ne b3, Function.update_of_ne b4]
    have hs1 : (cX Ly n d j m aC bA cB1 cB2 cE).step r1 = .write (bA + k) (bitW b) r2 := by
      rw [selX_5 Ly n d j m aC bA cB1 cB2 cE hw r1 (by rw [r1lo 0 (by decide)]; exact h0)
        (by rw [r1lo 2 (by decide)]; exact h2)]
      unfold sampOp
      have e1 : r1 sk = r sk := by simp [r1, sk, sph, sc, sb, Function.update_apply]
      have e2 : (r1 sph).val = 1 := by simp only [r1, Function.update_self]; exact v1
      have e3 : r1 sb = bitW b := by simp [r1, sk, sph, sc, sb, Function.update_apply]
      have hlt1 : (r1 sk).val < m := by rw [e1]; exact hlt
      rw [dif_pos hlt1, if_neg (by omega), e3, e1, hk]
    rw [show f + (2 * J + 2) = (f + (2 * J + 1)) + 1 by ring, Machine.run_succ_write _ _ _ _ _ hs1]
    have hc' : (r2 sc).val = c' := by
      simp only [r2, r1, c', sk, sph, sc, sb, Function.update_apply]
      simp only [show (25 : Fin (960 + 3)) ≠ 26 by decide, show (25 : Fin (960 + 3)) ≠ 27 by decide,
        if_false, if_true]
      simp only [wd]; rw [ScanHT2.ofNat_val (by split_ifs <;> omega)]; split_ifs <;> rfl
    have := ih (k + 1) c' r2 (Function.update mem (bA + k) (bitW b)) (by omega)
      (by rw [show r2 0 = r 0 by simp only [r2]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r1lo 0 (by decide)]; exact h0)
      (by rw [show r2 2 = r 2 by simp only [r2]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r1lo 2 (by decide)]; exact h2)
      (by simp only [r2]; rw [Function.update_of_ne (by decide), Function.update_self];
          exact ScanHT2.ofNat_val hk1)
      (by simp only [r2, Function.update_self]; rfl) hc'
    rw [this, sE_congr m r r2 (by
      intro i a1 a2 a3 a4; simp only [r2, r1]
      rw [Function.update_of_ne a2, Function.update_of_ne a1, Function.update_of_ne a2,
        Function.update_of_ne a3, Function.update_of_ne a4])]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext bits
    simp only [Function.comp_apply, wB, PMF.map_comp, sTr_succ]
    congr 1; funext o; cases o <;> rfl

end samp

/-! ### The whole build run -/

theorem wrapOp_eq (r : Rg w) (op : Op w 960) : wrapOp r op = wrapG cleanup r op := by
  cases op <;> rfl

theorem regOK_cleanX (r : Rg w) : RegOK (cleanX r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cleanX, iP, iI, iF, iGh, iJ, iG]

section build

variable (Ly : CLook4.Lay) (n d j : ℕ) (m aC bA : ℕ) (cB1 cB2 cE : Circ w) (hw : 5 ≤ w)
include hw

theorem b2_run (hdet : cB2.Deterministic) (har : OblivCircuit.Circuit.MaxArity cB2 8)
    (hlen : cB2.length < 2 ^ w * 2 ^ w) (O : Oracle w) (r : Rg w) (mem : Mem w)
    (h0 : r 0 = wd w 6) (h2 : r 2 ≠ CLook4.four w) (hG : idx r = 0) (hJ : (r iJ).val = 0) :
    ∃ r'', RegOK r'' ∧ ∀ f, (cX Ly n d j m aC bA cB1 cB2 cE).run O
      (f + (2 * OblivCircuit.Circuit.cost cB2 + cB2.length + 1 + 1)) r mem =
        PMF.pure (some (r'', OptCompactLib.runD cB2 mem, circTrace cB2)) := by
  have hw3 : 3 ≤ w := by omega
  obtain ⟨r', hex, -, -⟩ := wrapG_exec (cX Ly n d j m aC bA cB1 cB2 cE) cleanX hw cB2 r
    (fun r1 hr1 => by
      rw [selX_6 Ly n d j m aC bA cB1 cB2 cE hw3 r1 (by rw [hr1 0 (by decide)]; exact h0)
        (by rw [hr1 2 (by decide)]; exact h2)])
    hdet har hlen O mem hG hJ
  refine ⟨cleanX r', regOK_cleanX r', fun f => ?_⟩
  apply hex.run_eq
  · exact selX_H Ly n d j m aC bA cB1 cB2 cE hw3 _ (by simp [cleanX])
  · omega

/-- Registers in the sampler, after reading the count `v`. -/
def r5Of (r : Rg w) (v : Word w) : Rg w := fun i => if i = 0 then wd w 5 else if i = sc then v
  else if i = sk then Word.zero w else if i = sph then Word.zero w else if i = sb then
    Word.zero w else r i

theorem build_runX (hn : n < 2 ^ w) (hd : 3 * n ≤ d) (hmw : m < 2 ^ w)
    (hdet1 : cB1.Deterministic) (har1 : OblivCircuit.Circuit.MaxArity cB1 8)
    (hlen1 : cB1.length < 2 ^ w * 2 ^ w)
    (hdet2 : cB2.Deterministic) (har2 : OblivCircuit.Circuit.MaxArity cB2 8)
    (hlen2 : cB2.length < 2 ^ w * 2 ^ w) (O : Oracle w) (mem : Mem w) :
    ∃ R : List Bool → Rg w, (∀ b, RegOK (R b)) ∧ ∀ f,
      (cX Ly n d j m aC bA cB1 cB2 cE).run O (f + ((n * 5 + 1 +
        (2 * OblivCircuit.Circuit.cost cB1 + cB1.length + 1) + 1) + (2 * m + 1) +
        (2 * OblivCircuit.Circuit.cost cB2 + cB2.length + 1 + 1))) zR mem =
      (seqSub m (OptCompactLib.runD cB1 (hm d j O mem n) aC).val).map (fun bits =>
        some (R bits, OptCompactLib.runD cB2 (wB bA (OptCompactLib.runD cB1 (hm d j O mem n)) 0 bits),
          hashTr n d ++ circTrace cB1 ++ [(false, aC)] ++ sTr bA 0 m ++ circTrace cB2)) := by
  have hw3 : 3 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  set M := cX Ly n d j m aC bA cB1 cB2 cE
  have e1 := DetExec.iter (M := M) (O := O) hS (hm d j O mem) (hTr d) 5 n
    (fun i hi => hash_iterG n d j hw3 M (fun r h0 h2 =>
      selX_hash Ly n d j m aC bA cB1 cB2 cE hw3 r h0 h2 h4) hn hd O mem i hi)
  rw [hS_zero] at e1
  set rE := Function.update (hS (w := w) n) 0 (CLook4.three w)
  have hz : ∀ x : Fin (960 + 3), x ≠ hc → hS (w := w) n x = Word.zero w := fun x hx => by
    simp only [hS]; rw [Function.update_of_ne hx]; rfl
  have s1 : M.step (hS n) = .sample 1 Nat.one_pos (fun _ => rE) := by
    rw [selX_hash Ly n d j m aC bA cB1 cB2 cE hw3 _ (hz 0 (by decide)) (hz 2 (by decide)) h4]
    unfold hstep
    have a1 : (hS (w := w) n hph).val = 0 := by rw [hz hph (by decide)]; rfl
    have a2 : (hS (w := w) n hc).val = n := by
      simp only [hS, Function.update_self]; exact ScanHT2.ofNat_val hn
    rw [if_pos a1, a2, if_neg (lt_irrefl n)]
  have rE0 : rE 0 = CLook4.three w := by simp [rE]
  have rE2 : rE 2 = Word.zero w := by
    simp only [rE]; rw [Function.update_of_ne (by decide)]; exact hz 2 (by decide)
  have z2 : Word.zero w ≠ CLook4.four w := (CLook4.four_ne_zero h4).symm
  have hG : idx rE = 0 := by
    simp only [idx, rE]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hz _ (by decide),
      hz _ (by decide)]
    simp [Word.zero]
  have hJ : (rE iJ).val = 0 := by
    simp only [rE]; rw [Function.update_of_ne (by decide), hz _ (by decide)]; rfl
  obtain ⟨r', hex, hlow, -⟩ := wrapG_exec M toCnt hw cB1 rE
    (fun r1 hr1 => selX_B1 Ly n d j m aC bA cB1 cB2 cE hw3 r1 (by rw [hr1 0 (by decide), rE0])
      (by rw [hr1 2 (by decide), rE2]; exact z2))
    hdet1 har1 hlen1 O (hm d j O mem n) hG hJ
  set mem1 := OptCompactLib.runD cB1 (hm d j O mem n)
  have t2 : toCnt r' 2 = Word.zero w := by
    simp only [toCnt]; rw [if_neg (by decide), if_neg (by decide), hlow 2 (by decide), rE2]
  have s4 : M.step (toCnt r') = .read aC (fun v => r5Of (toCnt r') v) := by
    rw [selX_4 Ly n d j m aC bA cB1 cB2 cE hw3 _ (by simp [toCnt]) (by rw [t2]; exact z2)]; rfl
  have D := ((e1.trans (DetExec.skip s1 (DetExec.refl _ _))).trans hex).trans
    (DetExec.read s4 (DetExec.refl (M := M) (O := O) (r5Of (toCnt r') (mem1 aC)) mem1))
  set r5 := r5Of (toCnt r') (mem1 aC)
  have hpre : ∀ f, M.run O (f + (n * 5 + 1 + (2 * OblivCircuit.Circuit.cost cB1 + cB1.length + 1) + 1))
      zR mem = (M.run O f r5 mem1).map (Option.map fun x =>
        (x.1, x.2.1, (hashTr n d ++ circTrace cB1 ++ [(false, aC)]) ++ x.2.2)) :=
    run_prefix (D.cast (by simp [hashTr]) (by ring))
  have v6 : ∀ x : Fin (960 + 3), x = iGh ∨ x = iJ ∨ x = iG → r5 x = Word.zero w := by
    rintro x hx
    have : x ≠ 0 ∧ x ≠ sc ∧ x ≠ sk ∧ x ≠ sph ∧ x ≠ sb := by
      rcases hx with rfl | rfl | rfl <;> decide
    simp only [r5, r5Of, toCnt]
    rw [if_neg this.1, if_neg this.2.1, if_neg this.2.2.1, if_neg this.2.2.2.1,
      if_neg this.2.2.2.2, if_neg this.1, if_pos hx]
  have r52 : r5 2 = Word.zero w := by
    simp only [r5, r5Of]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide)]; exact t2
  have hB2 : ∀ bits : List Bool, ∃ r'', RegOK r'' ∧ ∀ f, M.run O
      (f + (2 * OblivCircuit.Circuit.cost cB2 + cB2.length + 1 + 1)) (sE m r5)
        (wB bA mem1 0 bits) = PMF.pure (some (r'', OptCompactLib.runD cB2 (wB bA mem1 0 bits),
          circTrace cB2)) := fun bits =>
    b2_run Ly n d j m aC bA cB1 cB2 cE hw hdet2 har2 hlen2 O (sE m r5) _ (by simp [sE])
      (by simp only [sE]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), r52]; exact z2)
      (by simp only [idx, sE]
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            v6 _ (Or.inl rfl), v6 _ (Or.inr (Or.inr rfl))]; simp [Word.zero])
      (by simp only [sE]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), v6 _ (Or.inr (Or.inl rfl))]; rfl)
  choose R hRok hR using hB2
  refine ⟨R, hRok, fun f => ?_⟩
  rw [show f + ((n * 5 + 1 + (2 * OblivCircuit.Circuit.cost cB1 + cB1.length + 1) + 1) + (2 * m + 1) +
      (2 * OblivCircuit.Circuit.cost cB2 + cB2.length + 1 + 1)) =
      ((f + (2 * OblivCircuit.Circuit.cost cB2 + cB2.length + 1 + 1)) + (2 * m + 1)) +
        (n * 5 + 1 + (2 * OblivCircuit.Circuit.cost cB1 + cB1.length + 1) + 1) by ring, hpre]
  rw [samp_loop Ly n d j m aC bA cB1 cB2 cE hw3 hmw O _ m 0 (mem1 aC).val r5 mem1 (by omega)
    (by simp [r5, r5Of]) (by rw [r52]; exact z2) (by simp [r5, r5Of, sk, sc]; rfl)
    (by simp [r5, r5Of, sk, sc, sph]; rfl) (by simp [r5, r5Of, sc])]
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1; funext bits
  rw [show (cX Ly n d j m aC bA cB1 cB2 cE) = M from rfl, hR bits]
  simp only [PMF.pure_map, Function.comp_apply, Option.map_some, hashTr, List.append_assoc,
    List.cons_append, List.nil_append]

end build

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkLevelX =====
section

/-! # OblivRAMLib2.CkLevelX — `level_spec` with a frame for words `8–15` of the records -/

namespace OblivRAMLib2.CkLevelX

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

theorem level_specX {n : ℕ} (d B : ℕ) (hw : 2 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (mem : ℕ → Word w) (h : LevInv d K V b st mem) :
    LevInv d K V b (step b st) (runD (levC d n B) mem) ∧
      (∀ a, a < d ∨ d + 16 * (2 * n) ≤ a → runD (levC d n B) mem a = mem a) ∧
      (∀ p < 2 * n, ∀ c, 8 ≤ c → c < 16 → runD (levC d n B) mem (cl d p c) = mem (cl d p c)) := by
  classical
  set N := 2 * n with hN
  have hsm : ∀ m, m ≤ 2 * n + 3 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hpos : ∀ (i : Fin n) (t : Fin 2), 2 * (i : ℕ) + t < N := by
    intro i t; have := i.2; have := t.2; omega
  -- stage 1
  set m1 := runD (p1C (w := w) d N B) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 6, cl d p 5])
    (fun _ _ l => if l.getD 0 gz = wN w 1 then l.getD 1 gz else wN w B) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← p1C, ← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'; exact f1 _ (fun p' _ => by unfold cl; omega)
  set key1 : ℕ → ℕ := fun p => (m1 (cl d p 0)).val with hkey1
  have hkey1_rec : ∀ (i : Fin n) (t : Fin 2),
      key1 (2 * i + t) = if st i = 1 then b i t else B := by
    intro i t
    obtain ⟨-, -, -, -, h5, h6⟩ := h i t
    simp only [hkey1]; rw [a1 _ (hpos i t), h6, h5]
    have hc := code_lt (st i) t (hst i)
    by_cases hs : st i = 1
    · rw [if_pos ((wN_inj (by omega) (by omega)).2 ((code_one _ _ (hst i) t.2).2 hs)), if_pos hs,
        wN_val (lt_trans (hb i t) hB)]
    · rw [if_neg (fun e => hs ((code_one _ _ (hst i) t.2).1 ((wN_inj (by omega) (by omega)).1 e))),
        if_neg hs, wN_val hB]
  -- stage 2: sort by bin
  set m2 := runD (sortR (w := w) d N) m1 with hm2
  obtain ⟨σ1, s1rec, s1mono, s1fr⟩ := sortR_spec d N m1
  rw [← hm2] at s1rec s1mono s1fr
  set y2 : ℕ → ℕ := fun q => (m2 (cl d q 0)).val with hy2
  have y2m : Mono N y2 := by
    intro a c hac hc; have := s1mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m2 (cl d a 0)).val ≤ (m2 (cl d c 0)).val
    simpa [recR, cl] using this
  have y2k : ∀ q : Fin N, y2 q = key1 (σ1 q) := by
    intro q; simp only [hy2, hkey1]; rw [sortR_word s1rec q 0 (by norm_num)]
  -- stage 3: light flags
  set m3 := runD (p2C (w := w) d N) m2 with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 7 N (winSrc d)
    (fun p _ l => if heavyB N p l then gz else wN w 1) (by norm_num)
    (fun p p' _ _ => by simp only [winSrc, List.mem_map, List.mem_range, cl]; omega) m2
  rw [← p2C, ← hm3] at a3 f3
  have m3o : ∀ p c, c < 16 → c ≠ 7 → m3 (cl d p c) = m2 (cl d p c) := by
    intro p c hc hc'; exact f3 _ (fun p' _ => by unfold cl; omega)
  have hlight : ∀ q, q < N → (m3 (cl d q 7) = wN w 1 ↔ (grp N y2 (y2 q)).card ≤ 3) := by
    intro q hq
    rw [a3 q hq]
    have hl : ∀ k, k < 7 → ((winSrc d q).map m2).getD k gz = m2 (cl d (q + k - 3) 0) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by simp [winSrc]; omega)]
      simp [winSrc]
    have hiff : heavyB N q ((winSrc d q).map m2) ↔ 4 ≤ (grp N y2 (y2 q)).card := by
      rw [win4 y2m hq]
      unfold heavyB
      constructor
      · rintro ⟨a, ha, h1, h2, e1, e2⟩
        rw [hl a (by omega), hl 3 (by omega)] at e1
        rw [hl (a + 3) (by omega), hl 3 (by omega)] at e2
        rw [show q + 3 - 3 = q by omega] at e1 e2
        rw [show q + (a + 3) - 3 = q + a by omega] at e2
        exact ⟨a, by omega, h1, h2, by simp only [hy2]; rw [e1], by simp only [hy2]; rw [e2]⟩
      · rintro ⟨a, ha, h1, h2, e1, e2⟩
        refine ⟨a, by omega, h1, h2, ?_, ?_⟩
        · rw [hl a (by omega), hl 3 (by omega), show q + 3 - 3 = q by omega]
          exact Fin.ext e1
        · rw [hl (a + 3) (by omega), hl 3 (by omega), show q + 3 - 3 = q by omega,
            show q + (a + 3) - 3 = q + a by omega]
          exact Fin.ext e2
    by_cases hh : heavyB N q ((winSrc d q).map m2)
    · rw [if_pos hh]
      have := hiff.1 hh
      constructor
      · intro e; exfalso
        have := congrArg Fin.val e; rw [hsm 1 (by omega)] at this; simp [gz, Word.zero] at this
      · intro; omega
    · rw [if_neg hh]
      have := mt hiff.2 hh
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  -- stage 4: key by position
  set m4 := runD (p3C (w := w) d N) m3 with hm4
  obtain ⟨a4, f4⟩ := wpass_spec (w := w) d 0 N (fun p => [cl d p 4, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m3
  rw [← p3C, ← hm4] at a4 f4
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a4
  have m4o : ∀ p c, 0 < c → c < 16 → m4 (cl d p c) = m3 (cl d p c) := by
    intro p c hc hc'; exact f4 _ (fun p' _ => by unfold cl; omega)
  -- records of m2 come from `mem`
  have m2w : ∀ (q : Fin N) c, 0 < c → c < 16 → m2 (cl d q c) = mem (cl d (σ1 q) c) := by
    intro q c hc hc'; rw [sortR_word s1rec q c hc', m1o _ _ hc hc']
  have key4 : ∀ q : Fin N, (m4 (cl d q 0)).val = σ1 q := by
    intro q
    rw [a4 q q.2, m3o _ _ (by norm_num) (by norm_num), m3o _ _ (by norm_num) (by norm_num),
      m2w q 4 (by norm_num) (by norm_num), m2w q 1 (by norm_num) (by norm_num)]
    obtain ⟨i, t, he⟩ := pos_split (σ1 q).2
    obtain ⟨h1, -, -, h4, -⟩ := h i t
    rw [he, h1, h4, hsm i (by have := i.2; omega), hsm t (by have := t.2; omega), hsm _ (by
      have := i.2; have := t.2; omega)]
  -- stage 5: sort back
  set m5 := runD (sortR (w := w) d N) m4 with hm5
  obtain ⟨σ2, s2rec, s2mono, s2fr⟩ := sortR_spec d N m4
  rw [← hm5] at s2rec s2mono s2fr
  have hid : ∀ p : Fin N, ((σ1 (σ2 p)) : ℕ) = p := by
    intro p
    have hm5m : Mono N (fun q => (m5 (cl d q 0)).val) := by
      intro a c hac hc; have := s2mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
      simpa [recR, cl] using this
    have := sorted_perm_id (σ2.trans σ1) (x := fun q => q)
      (y := fun q => (m5 (cl d q 0)).val) (fun i => rfl)
      (fun i => by
        simp only [Equiv.trans_apply]; rw [sortR_word s2rec i 0 (by norm_num), key4]) hm5m p p.2
    rw [sortR_word s2rec p 0 (by norm_num), key4] at this
    exact this
  -- words of m5
  have m5w : ∀ (p : Fin N) c, 0 < c → c < 7 → m5 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'
    rw [sortR_word s2rec p c (by omega), m4o _ _ hc (by omega), m3o _ _ (by omega) (by omega),
      m2w _ c hc (by omega), hid]
  have m5w8 : ∀ (p : Fin N) c, 8 ≤ c → c < 16 → m5 (cl d p c) = mem (cl d p c) := by
    intro p c hc hc'
    rw [sortR_word s2rec p c (by omega), m4o _ _ (by omega) hc', m3o _ _ hc' (by omega),
      m2w _ c (by omega) hc', hid]
  have m5l : ∀ (i : Fin n) (t : Fin 2), st i = 1 →
      (m5 (cl d (2 * i + t) 7) = wN w 1 ↔ deg b st (b i t) ≤ 3) := by
    intro i t hs
    set p : Fin N := ⟨2 * i + t, hpos i t⟩
    have e7 : m5 (cl d (2 * i + t) 7) = m3 (cl d (σ2 p) 7) := by
      rw [show 2 * (i : ℕ) + t = (p : ℕ) from rfl, sortR_word s2rec p 7 (by norm_num),
        m4o _ _ (by norm_num) (by norm_num)]
    rw [e7, hlight _ (σ2 p).2, y2k, hid, grp_perm σ1 (fun q => y2k q)]
    have hk : key1 p = b i t := by rw [show (p : ℕ) = 2 * i + t from rfl, hkey1_rec, if_pos hs]
    rw [hk, grp, card_pos]
    unfold deg
    have : (Finset.univ.filter fun x : Fin n × Fin 2 => key1 (2 * x.1 + x.2) = b i t) =
        (Finset.univ.filter fun x : Fin n × Fin 2 => st x.1 = 1 ∧ b x.1 x.2 = b i t) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkey1_rec]
      split_ifs with hx
      · simp [hx]
      · simp only [hx, false_and, iff_false]; have := hb i t; omega
    rw [this]
  -- stage 6: state update
  set m6 := runD (p4C (w := w) d N) m5 with hm6
  obtain ⟨a6, f6⟩ := wpass_spec (w := w) d 6 N
    (fun p => [cl d (2 * (p / 2)) 7, cl d (2 * (p / 2) + 1) 7])
    (fun p old l => if old = wN w 1 then
      (if l.getD 0 gz = wN w 1 then wN w (if p % 2 = 0 then 2 else 3)
       else if l.getD 1 gz = wN w 1 then wN w (if p % 2 = 1 then 2 else 3) else wN w 1)
      else old) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m5
  rw [← p4C, ← hm6] at a6 f6
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a6
  have m6o : ∀ p c, c < 16 → c ≠ 6 → m6 (cl d p c) = m5 (cl d p c) := by
    intro p c hc hc'; exact f6 _ (fun p' _ => by unfold cl; omega)
  have hrun : runD (levC d n B) mem = m6 := by
    unfold levC; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨fun i t => ?_, fun a ha => ?_, fun p hp c hc hc' => ?_⟩
  · set p : Fin N := ⟨2 * i + t, hpos i t⟩
    have hp : (2 * (i : ℕ) + t) = (p : ℕ) := rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 1 (by norm_num) (by norm_num), ← hp, h1]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 2 (by norm_num) (by norm_num), ← hp, h2]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 3 (by norm_num) (by norm_num), ← hp, h3]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 4 (by norm_num) (by norm_num), ← hp, h4]
    · rw [m6o _ _ (by norm_num) (by norm_num), hp, m5w p 5 (by norm_num) (by norm_num), ← hp, h5]
    · rw [a6 _ (hpos i t), m5w p 6 (by norm_num) (by norm_num), ← hp, h6]
      have hd2 : (2 * (i : ℕ) + t) / 2 = i := by have := t.2; omega
      have hm2 : (2 * (i : ℕ) + t) % 2 = t := by have := t.2; omega
      rw [hd2, hm2]
      have hc3 := code_lt (st i) t (hst i)
      by_cases hs : st i = 1
      · have hc1 : code (st i) t = 1 := (code_one _ _ (hst i) t.2).2 hs
        rw [hc1, if_pos rfl]
        have l0 := m5l i 0 hs
        have l1 := m5l i 1 hs
        simp only [Fin.val_zero, Fin.val_one, add_zero] at l0 l1
        have ht := t.2
        unfold step; rw [if_pos hs]
        by_cases q0 : deg b st (b i 0) ≤ 3
        · rw [if_pos (l0.2 q0), if_pos q0]
          congr 1; unfold code; split_ifs <;> omega
        · rw [if_neg (fun e => q0 (l0.1 e)), if_neg q0]
          by_cases q1 : deg b st (b i 1) ≤ 3
          · rw [if_pos (l1.2 q1), if_pos q1]
            congr 1; unfold code; split_ifs <;> omega
          · rw [if_neg (fun e => q1 (l1.1 e)), if_neg q1]
            simp [code]
      · have hne : wN w (code (st i) t) ≠ wN w 1 := by
          intro e
          exact hs ((code_one _ _ (hst i) t.2).1 ((wN_inj (by omega) (by omega)).1 e))
        rw [if_neg hne]
        unfold step; rw [if_neg hs]
  · have e1 : m6 a = m5 a := f6 a (fun p hp => by unfold cl; omega)
    have e2 : m5 a = m4 a := s2fr a ha
    have e3 : m4 a = m3 a := f4 a (fun p hp => by unfold cl; omega)
    have e4 : m3 a = m2 a := f3 a (fun p hp => by unfold cl; omega)
    have e5 : m2 a = m1 a := s1fr a ha
    have e6 : m1 a = mem a := f1 a (fun p hp => by unfold cl; omega)
    rw [e1, e2, e3, e4, e5, e6]
  · rw [m6o _ _ hc' (by omega)]
    exact m5w8 ⟨p, hp⟩ c hc hc'
end OblivRAMLib2.CkLevelX
end


-- ===== Solutions.OblivRAMLib2.CkShrinkA =====
section

/-! # OblivRAMLib2.CkShrinkA — sorting by distinct keys; peeling restricted to a prefix of slots

* `sort_rank`: after a sort with distinct keys, output record `q` is the input record of rank `q`.
* `pair_rank`: ranks of pair keys `2 f(p/2) + p%2`.
* `deg_restrict`, `step_restrict`: one peeling round on the slots `< M` of an arrangement
  `e` agrees with the global round when every active element lies in those slots. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

/-- Rank of position `p` among `[0, N)` under keys `x`. -/
def rnk (N : ℕ) (x : ℕ → ℕ) (p : ℕ) : ℕ := ((Finset.range N).filter fun a => x a < x p).card

theorem sort_rank {N : ℕ} (σ : Equiv.Perm (Fin N)) {x y : ℕ → ℕ}
    (h : ∀ i : Fin N, y i = x (σ i)) (hm : Mono N y)
    (hinj : ∀ a b, a < N → b < N → x a = x b → a = b) (q : Fin N) :
    rnk N x (σ q) = q := by
  classical
  have hlt : ∀ a b : Fin N, y a < y b → a < b := by
    intro a b hab; by_contra hc; push Not at hc; have := hm b a hc a.2; omega
  have hlt2 : ∀ a b : Fin N, a < b → y a < y b := by
    intro a b hab
    have h1 := hm a b hab.le b.2
    have hne : y a ≠ y b := by
      intro e; rw [h, h] at e
      have := hinj _ _ (σ a).2 (σ b).2 e
      have := σ.injective (Fin.ext this); rw [this] at hab; exact lt_irrefl _ hab
    omega
  unfold rnk
  rw [← Finset.card_range (q : ℕ)]
  symm
  apply Finset.card_bij (fun a ha => (σ ⟨a, by have := Finset.mem_range.1 ha; omega⟩ : ℕ))
  · intro a ha
    have ha' := Finset.mem_range.1 ha
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨(σ _).2, ?_⟩
    rw [← h, ← h]; exact hlt2 _ _ (by show a < (q : ℕ); exact ha')
  · intro a ha b hb e
    have := σ.injective (Fin.ext e)
    simpa using congrArg Fin.val this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨σ.symm ⟨p, hp.1⟩, ?_, by simp⟩
    rw [Finset.mem_range]
    have : y (σ.symm ⟨p, hp.1⟩) < y q := by
      rw [h, h]; simpa using hp.2
    exact hlt _ _ this

theorem sum_range_pairs (g : ℕ → ℕ) : ∀ M : ℕ,
    ∑ p ∈ Finset.range (2 * M), g p = ∑ a ∈ Finset.range M, (g (2 * a) + g (2 * a + 1))
  | 0 => by simp
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_pairs g M]
    ring

/-- Ranks of pair keys. -/
theorem pair_rank {M : ℕ} (f : ℕ → ℕ) (hf : ∀ a b, a < M → b < M → f a = f b → a = b)
    (q t : ℕ) (hq : q < M) (ht : t < 2) :
    rnk (2 * M) (fun p => 2 * f (p / 2) + p % 2) (2 * q + t) =
      2 * ((Finset.range M).filter fun a => f a < f q).card + t := by
  classical
  unfold rnk
  have e1 : (2 * q + t) / 2 = q := by omega
  have e2 : (2 * q + t) % 2 = t := by omega
  simp only [e1, e2]
  rw [Finset.card_filter, Finset.card_filter, sum_range_pairs, Finset.mul_sum]
  have key : ∀ a ∈ Finset.range M,
      ((if 2 * f (2 * a / 2) + 2 * a % 2 < 2 * f q + t then 1 else 0) +
        (if 2 * f ((2 * a + 1) / 2) + (2 * a + 1) % 2 < 2 * f q + t then 1 else 0)) =
      2 * (if f a < f q then 1 else 0) + (if a = q then t else 0) := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    have d1 : 2 * a / 2 = a := by omega
    have d2 : 2 * a % 2 = 0 := by omega
    have d3 : (2 * a + 1) / 2 = a := by omega
    have d4 : (2 * a + 1) % 2 = 1 := by omega
    rw [d1, d2, d3, d4]
    by_cases haq : a = q
    · subst haq; simp only [lt_irrefl, if_false, if_true]; interval_cases t <;> simp
    · rw [if_neg haq]
      have hne : f a ≠ f q := fun e => haq (hf a q ha' hq e)
      by_cases hl : f a < f q
      · rw [if_pos (by omega), if_pos (by omega), if_pos hl]
      · rw [if_neg (by omega), if_neg (by omega), if_neg hl]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range M) q,
    if_pos (Finset.mem_range.2 hq)]

/-! ### Peeling on a prefix of slots -/

section restrict

variable {n M : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (e : Fin n → Fin n)

/-- The slot-`q` view of `g` under the arrangement `e`, for slots `< M`. -/
def rv {α : Type*} (hM : M ≤ n) (g : Fin n → α) : Fin M → α :=
  fun q => g (e (Fin.castLE hM q))

theorem deg_restrict (hM : M ≤ n) (he : Function.Injective e)
    (hact : ∀ q : Fin n, st (e q) = 1 → q.val < M) (v : ℕ) :
    deg (fun q t => rv e hM b q t) (rv e hM st) v = deg b st v := by
  classical
  unfold deg
  apply Finset.card_bij (fun x _ => (e (Fin.castLE hM x.1), x.2))
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have h1 := he h.1
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) h.2
  · intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have hbij : Function.Bijective e := (Finite.injective_iff_bijective).1 he
    obtain ⟨q, hq⟩ := hbij.2 y.1
    have hqM : q.val < M := hact q (by rw [hq]; exact hy'.1)
    have hc : Fin.castLE hM ⟨q, hqM⟩ = q := Fin.ext rfl
    refine ⟨(⟨q, hqM⟩, y.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show st (e (Fin.castLE hM ⟨q, hqM⟩)) = 1 ∧ b (e (Fin.castLE hM ⟨q, hqM⟩)) y.2 = v
      rw [hc, hq]; exact hy'
    · simp only [hc, hq]

theorem step_restrict (hM : M ≤ n) (he : Function.Injective e)
    (hact : ∀ q : Fin n, st (e q) = 1 → q.val < M) (q : Fin M) :
    step (fun q t => rv e hM b q t) (rv e hM st) q = step b st (e (Fin.castLE hM q)) := by
  unfold step
  rw [deg_restrict b st e hM he hact, deg_restrict b st e hM he hact]
  rfl

end restrict

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkShrinkB =====
section

/-! # OblivRAMLib2.CkShrinkB — one shrinking peeling round

Records `[0, 2n)` at base `d` hold the endpoints of the elements in an arrangement `e`:
slot `q` (records `2q`, `2q+1`) holds element `e q` (`GRec`; word `9` = original index).
If every active element sits in a slot `< M` (`ActIn`), the round `roundC d n B M`
(index the slots `< M`, one peeling level on them, compaction sort of the slots `< M` by
`(inactive, original index)`) performs one global peeling step and leaves every still-active
element in a slot `< nAct`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

/-- Slot `q` holds element `e q`. -/
def GRec {n : ℕ} (d : ℕ) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ)
    (e : Fin n → Fin n) (mem : ℕ → Word w) : Prop :=
  ∀ (q : Fin n) (t : Fin 2),
    mem (cl d (2 * q + t) 1) = wN w t ∧ mem (cl d (2 * q + t) 2) = K (e q) ∧
    mem (cl d (2 * q + t) 3) = V (e q) ∧ mem (cl d (2 * q + t) 5) = wN w (b (e q) t) ∧
    mem (cl d (2 * q + t) 6) = wN w (code (st (e q)) t) ∧ mem (cl d (2 * q + t) 9) = wN w (e q)

/-- Every active element sits in a slot `< M`. -/
def ActIn {n : ℕ} (st : Fin n → ℕ) (e : Fin n → Fin n) (M : ℕ) : Prop :=
  ∀ q : Fin n, st (e q) = 1 → q.val < M

noncomputable def idxC (d M : ℕ) : Circuit (Word w) :=
  wpass d 4 (2 * M) (fun _ => []) (fun p _ _ => wN w (p / 2))

/-- Compaction key: `2 (c + index) + side` with `c = 0` for active, `n` for inactive. -/
noncomputable def cmpC (d n N : ℕ) : Circuit (Word w) :=
  wpass d 0 N (fun p => [cl d p 6, cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * ((if l.getD 0 gz = wN w 1 then 0 else n) + (l.getD 1 gz).val) +
      (l.getD 2 gz).val))

noncomputable def roundC (d n B M : ℕ) : Circuit (Word w) :=
  idxC d M ++ levC d M B ++ cmpC d n (2 * M) ++ sortR d (2 * M)

theorem det_roundC (d n B M : ℕ) : (roundC (w := w) d n B M).Deterministic := by
  unfold roundC idxC cmpC
  repeat' first | apply det_append | apply det_wpass | apply det_sortR | apply det_levC

theorem arity_roundC (d n B M : ℕ) : (roundC (w := w) d n B M).MaxArity 8 := by
  unfold roundC idxC cmpC
  repeat' first | apply arity_append | apply arity_sortR | apply arity_levC
  all_goals (apply arity_wpass; intro p; first | simp [winSrc] | exact Nat.zero_le _)

theorem cost_roundC (d n B M : ℕ) : (roundC (w := w) d n B M).cost ≤
    3 * (10 ^ 66 * (2 * M) * Nat.clog 2 (2 * M)) + 64 * (2 * M) := by
  unfold roundC idxC cmpC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 4 (2 * M) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (fun p => by simp)
  have h2 := cost_levC (w := w) d M B
  have h3 := cost_wpass (w := w) d 0 (2 * M) (fun p => [cl d p 6, cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * ((if l.getD 0 gz = wN w 1 then 0 else n) + (l.getD 1 gz).val) +
      (l.getD 2 gz).val)) (fun p => by simp)
  have h4 := cost_sortR (w := w) d (2 * M)
  omega

/-- Rank of `a` among the slots `< M` under `f`. -/
def rkS (M : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ := ((Finset.range M).filter fun a' => f a' < f a).card

theorem rkS_lt {M : ℕ} (f : ℕ → ℕ) {a b : ℕ} (ha : a < M) (h : f a < f b) :
    rkS M f a < rkS M f b := by
  classical
  unfold rkS
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, by omega⟩)]
  exact ⟨a, by simp [ha, h], by simp⟩

theorem rkS_inj {M : ℕ} (f : ℕ → ℕ) (hf : ∀ a b, a < M → b < M → f a = f b → a = b)
    {a b : ℕ} (ha : a < M) (hb : b < M) (h : rkS M f a = rkS M f b) : a = b := by
  rcases lt_trichotomy (f a) (f b) with h1 | h1 | h1
  · have := rkS_lt f ha h1; omega
  · exact hf a b ha hb h1
  · have := rkS_lt f hb h1; omega

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkShrinkC =====
section

/-! # OblivRAMLib2.CkShrinkC — `round_spec`: one shrinking round is one global peeling step -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel OblivRAMLib2.CkLevelX

variable {w : ℕ}

theorem step_le3' {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (h : ∀ i, st i ≤ 3) (i : Fin n) :
    step b st i ≤ 3 := by
  unfold step; have := h i; split_ifs <;> omega

theorem step_inact {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (i : Fin n) (h : st i ≠ 1) :
    step b st i = st i := by
  unfold step; rw [if_neg h]

theorem round_spec {n : ℕ} (d B M : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (e : Fin n → Fin n) (he : Function.Injective e)
    (hM : M ≤ n) (mem : ℕ → Word w) (hG : GRec d K V b st e mem) (hA : ActIn st e M) :
    ∃ e' : Fin n → Fin n, Function.Injective e' ∧
      GRec d K V b (step b st) e' (runD (roundC d n B M) mem) ∧
      ActIn (step b st) e' (nAct (step b st)) ∧
      ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (roundC d n B M) mem a = mem a := by
  classical
  have hsm : ∀ m, m ≤ 4 * n + 3 → (wN w m).val = m := fun m hm => wN_val (by omega)
  set stp := step b st with hstp
  have hstp3 : ∀ i, stp i ≤ 3 := step_le3' b st hst
  -- stage 1: index the slots `< M`
  set m1 := runD (idxC (w := w) d M) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 4 (2 * M) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (by norm_num) (fun p p' _ _ => by simp) mem
  rw [← idxC, ← hm1] at a1 f1
  have m1o : ∀ p c, c < 16 → c ≠ 4 → m1 (cl d p c) = mem (cl d p c) := fun p c hc hc' =>
    f1 _ (fun p' _ h => by have := cl_inj (by norm_num) hc h; omega)
  have m1far : ∀ a, (a < d ∨ d + 16 * (2 * M) ≤ a) → m1 a = mem a := fun a ha =>
    f1 _ (fun p hp h => by unfold cl at h; omega)
  have hLev : LevInv d (rv e hM K) (rv e hM V) (fun q t => rv e hM b q t) (rv e hM st) m1 := by
    intro q t
    obtain ⟨g1, g2, g3, g5, g6, -⟩ := hG (Fin.castLE hM q) t
    simp only [Fin.coe_castLE] at g1 g2 g3 g5 g6
    have hp : 2 * (q : ℕ) + t < 2 * M := by have := q.2; have := t.2; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1o _ _ (by norm_num) (by norm_num)]; exact g1
    · rw [m1o _ _ (by norm_num) (by norm_num)]; exact g2
    · rw [m1o _ _ (by norm_num) (by norm_num)]; exact g3
    · rw [a1 _ hp]; congr 1; have := t.2; omega
    · rw [m1o _ _ (by norm_num) (by norm_num)]; exact g5
    · rw [m1o _ _ (by norm_num) (by norm_num)]; exact g6
  -- stage 2: one level on the slots `< M`
  obtain ⟨L2, F2, W2⟩ := level_specX (w := w) d B (by omega) hB (rv e hM K) (rv e hM V)
    (fun q t => rv e hM b q t) (fun q t => hb _ _) (rv e hM st) (fun q => hst _) m1 hLev
  set m2 := runD (levC (w := w) d M B) m1 with hm2
  have hstepR : ∀ q : Fin M, step (fun q t => rv e hM b q t) (rv e hM st) q =
      stp (e (Fin.castLE hM q)) := fun q => step_restrict b st e hM he hA q
  -- stage 3: compaction keys
  set fK : ℕ → ℕ := fun a => if h : a < M then
    (if stp (e (Fin.castLE hM ⟨a, h⟩)) = 1 then 0 else n) + (e (Fin.castLE hM ⟨a, h⟩)).val
    else 0 with hfK
  have fK_lt : ∀ a (h : a < M), stp (e (Fin.castLE hM ⟨a, h⟩)) = 1 → fK a < n := by
    intro a h ha; simp only [hfK, dif_pos h, if_pos ha]; omega
  have fK_ge : ∀ a (h : a < M), stp (e (Fin.castLE hM ⟨a, h⟩)) ≠ 1 → n ≤ fK a := by
    intro a h ha; simp only [hfK, dif_pos h, if_neg ha]; omega
  have fK_inj : ∀ a a', a < M → a' < M → fK a = fK a' → a = a' := by
    intro a a' ha ha' hE
    have hinj : e (Fin.castLE hM ⟨a, ha⟩) = e (Fin.castLE hM ⟨a', ha'⟩) → a = a' := by
      intro h; have := he h; simpa using congrArg Fin.val this
    apply hinj; apply Fin.ext
    have e1 := (e (Fin.castLE hM ⟨a, ha⟩)).2
    have e2 := (e (Fin.castLE hM ⟨a', ha'⟩)).2
    simp only [hfK, dif_pos ha, dif_pos ha'] at hE
    split_ifs at hE <;> omega
  set m3 := runD (cmpC (w := w) d n (2 * M)) m2 with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 0 (2 * M) (fun p => [cl d p 6, cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * ((if l.getD 0 gz = wN w 1 then 0 else n) + (l.getD 1 gz).val) +
      (l.getD 2 gz).val)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m2
  rw [← cmpC, ← hm3] at a3 f3
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a3
  have m3o : ∀ p c, 0 < c → c < 16 → m3 (cl d p c) = m2 (cl d p c) := fun p c hc hc' =>
    f3 _ (fun p' _ h => by have := cl_inj (by norm_num) hc' h; omega)
  have m3far : ∀ a, (a < d ∨ d + 16 * (2 * M) ≤ a) → m3 a = m2 a := fun a ha =>
    f3 _ (fun p hp h => by unfold cl at h; omega)
  -- words of `m2` at the slots `< M`
  have m2w : ∀ (q : Fin M) (t : Fin 2),
      m2 (cl d (2 * q + t) 1) = wN w t ∧ m2 (cl d (2 * q + t) 2) = K (e (Fin.castLE hM q)) ∧
      m2 (cl d (2 * q + t) 3) = V (e (Fin.castLE hM q)) ∧
      m2 (cl d (2 * q + t) 5) = wN w (b (e (Fin.castLE hM q)) t) ∧
      m2 (cl d (2 * q + t) 6) = wN w (code (stp (e (Fin.castLE hM q))) t) ∧
      m2 (cl d (2 * q + t) 9) = wN w (e (Fin.castLE hM q)) := by
    intro q t
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := L2 q t
    have hp : 2 * (q : ℕ) + t < 2 * M := by have := q.2; have := t.2; omega
    refine ⟨h1, h2, h3, h5, by rw [h6, hstepR], ?_⟩
    rw [W2 _ hp 9 (by norm_num) (by norm_num), m1o _ _ (by norm_num) (by norm_num)]
    have := (hG (Fin.castLE hM q) t).2.2.2.2.2
    simpa using this
  have key3 : ∀ p, p < 2 * M → (m3 (cl d p 0)).val = 2 * fK (p / 2) + p % 2 := by
    intro p hp
    obtain ⟨q, t, rfl⟩ := pos_split hp
    obtain ⟨h1, -, -, -, h6, h9⟩ := m2w q t
    rw [a3 _ hp, h6, h9, h1]
    have hq2 : (2 * (q : ℕ) + t) / 2 = q := by have := t.2; omega
    have ht2 : (2 * (q : ℕ) + t) % 2 = t := by have := t.2; omega
    rw [hq2, ht2]
    have hc3 := code_lt (stp (e (Fin.castLE hM q))) t (hstp3 _)
    have ht := t.2
    have hel := (e (Fin.castLE hM q)).2
    simp only [hfK, dif_pos q.2]
    have hiff : wN w (code (stp (e (Fin.castLE hM q))) t) = wN w 1 ↔
        stp (e (Fin.castLE hM q)) = 1 := by
      rw [wN_inj (by omega) (by omega)]; exact code_one _ _ (hstp3 _) ht
    have hv1 : (wN w (e (Fin.castLE hM q) : ℕ)).val = (e (Fin.castLE hM q) : ℕ) :=
      wN_val (by omega)
    have hv2 : (wN w (t : ℕ)).val = t := wN_val (by omega)
    by_cases ha : stp (e (Fin.castLE hM q)) = 1
    · rw [if_pos (hiff.2 ha), if_pos ha, hv1, hv2]
      exact wN_val (by omega)
    · rw [if_neg (fun h => ha (hiff.1 h)), if_neg ha, hv1, hv2]
      exact wN_val (by omega)
  -- stage 4: compaction sort
  set m4 := runD (sortR (w := w) d (2 * M)) m3 with hm4
  obtain ⟨σ, s4rec, s4mono, s4fr⟩ := sortR_spec d (2 * M) m3
  rw [← hm4] at s4rec s4mono s4fr
  set x : ℕ → ℕ := fun p => 2 * fK (p / 2) + p % 2 with hx
  set y : ℕ → ℕ := fun q => (m4 (cl d q 0)).val with hy
  have yx : ∀ q : Fin (2 * M), y q = x (σ q) := by
    intro q; simp only [hy, hx]; rw [sortR_word s4rec q 0 (by norm_num), key3 _ (σ q).2]
  have ym : Mono (2 * M) y := by
    intro a c hac hc; have := s4mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m4 (cl d a 0)).val ≤ (m4 (cl d c 0)).val
    simpa [recR, cl] using this
  have xinj : ∀ a c, a < 2 * M → c < 2 * M → x a = x c → a = c := by
    intro a c ha hc hE
    simp only [hx] at hE
    have h1 : fK (a / 2) = fK (c / 2) := by omega
    have h2 := fK_inj _ _ (by omega) (by omega) h1
    omega
  have hrank : ∀ q : Fin (2 * M), rnk (2 * M) x (σ q) = q := sort_rank σ yx ym xinj
  have hpair : ∀ a u, a < M → u < 2 → rnk (2 * M) x (2 * a + u) = 2 * rkS M fK a + u :=
    fun a u ha hu => pair_rank fK fK_inj a u ha hu
  have hsig : ∀ (q : ℕ) (hq : q < M) (u : ℕ) (hu : u < 2),
      (σ ⟨2 * q + u, by omega⟩ : ℕ) = 2 * ((σ ⟨2 * q, by omega⟩ : ℕ) / 2) + u ∧
      (σ ⟨2 * q, by omega⟩ : ℕ) / 2 < M ∧ rkS M fK ((σ ⟨2 * q, by omega⟩ : ℕ) / 2) = q := by
    intro q hq u hu
    have dec : ∀ v (hv : v < 2), ∃ a, a < M ∧ (σ ⟨2 * q + v, by omega⟩ : ℕ) = 2 * a + v ∧
        rkS M fK a = q := by
      intro v hv
      obtain ⟨a, t, ha⟩ := pos_split (σ ⟨2 * q + v, by omega⟩).2
      have r1 := hrank ⟨2 * q + v, by omega⟩
      rw [ha, hpair a t a.2 t.2] at r1
      simp only at r1
      refine ⟨a, a.2, ?_, by omega⟩
      rw [ha]; omega
    obtain ⟨a0, ha0, e0, r0⟩ := dec 0 (by norm_num)
    obtain ⟨a1', ha1, e1', r1'⟩ := dec u hu
    have := rkS_inj fK fK_inj ha1 ha0 (by rw [r1', r0])
    subst this
    simp only [add_zero] at e0
    refine ⟨by rw [e1', e0]; omega, by rw [e0]; omega, by rw [e0]; simpa using r0⟩
  -- the new arrangement
  set g : Fin n → Fin n := fun q => if h : q.val < M then
    ⟨(σ ⟨2 * q.val, by omega⟩ : ℕ) / 2, by have := (hsig q.val h 0 (by norm_num)).2.1; omega⟩
    else q with hg
  have g_lt : ∀ q : Fin n, (h : q.val < M) → (g q).val < M := by
    intro q h; simp only [hg, dif_pos h]; exact (hsig q.val h 0 (by norm_num)).2.1
  have g_inj : Function.Injective g := by
    intro q q' hE
    by_cases h : q.val < M
    · by_cases h' : q'.val < M
      · have r := (hsig q.val h 0 (by norm_num)).2.2
        have r' := (hsig q'.val h' 0 (by norm_num)).2.2
        have hE' := congrArg Fin.val hE
        simp only [hg, dif_pos h, dif_pos h'] at hE'
        rw [hE'] at r
        exact Fin.ext (r.symm.trans r')
      · have := g_lt q h; rw [hE] at this; simp only [hg, dif_neg h'] at this; omega
    · by_cases h' : q'.val < M
      · have := g_lt q' h'; rw [← hE] at this; simp only [hg, dif_neg h] at this; omega
      · simpa [hg, dif_neg h, dif_neg h'] using hE
  refine ⟨fun q => e (g q), fun q q' h => g_inj (he h), ?_, ?_, ?_⟩
  · -- the records
    have hrun : runD (roundC d n B M) mem = m4 := by
      unfold roundC; simp only [runD_append]; rfl
    rw [hrun]
    intro q t
    by_cases hq : q.val < M
    · obtain ⟨e1, e2, e3⟩ := hsig q.val hq t t.2
      set a := (σ ⟨2 * q.val, by omega⟩ : ℕ) / 2
      have hga : g q = Fin.castLE hM ⟨a, e2⟩ := by
        apply Fin.ext; simp only [hg, dif_pos hq, Fin.coe_castLE]; rfl
      have hpos : 2 * (q : ℕ) + t < 2 * M := by have := t.2; omega
      have hw4 : ∀ c, 0 < c → c < 16 → m4 (cl d (2 * q + t) c) = m2 (cl d (2 * a + t) c) := by
        intro c hc hc'
        have := sortR_word s4rec ⟨2 * q + t, hpos⟩ c hc'
        simp only at this
        rw [this, m3o _ _ hc hc']
        congr 2
      obtain ⟨h1, h2, h3, h5, h6, h9⟩ := m2w ⟨a, e2⟩ t
      simp only [hga]
      exact ⟨by rw [hw4 1 (by norm_num) (by norm_num)]; exact h1,
        by rw [hw4 2 (by norm_num) (by norm_num)]; exact h2,
        by rw [hw4 3 (by norm_num) (by norm_num)]; exact h3,
        by rw [hw4 5 (by norm_num) (by norm_num)]; exact h5,
        by rw [hw4 6 (by norm_num) (by norm_num)]; exact h6,
        by rw [hw4 9 (by norm_num) (by norm_num)]; exact h9⟩
    · have hgq : g q = q := by simp only [hg, dif_neg hq]
      have hin : st (e q) ≠ 1 := fun h => hq (hA q h)
      have hfar : ∀ c, c < 16 → m4 (cl d (2 * q + t) c) = mem (cl d (2 * q + t) c) := by
        intro c hc
        have hge : d + 16 * (2 * M) ≤ cl d (2 * q + t) c := by unfold cl; omega
        rw [s4fr _ (Or.inr hge), m3far _ (Or.inr hge), F2 _ (Or.inr hge), m1far _ (Or.inr hge)]
      obtain ⟨h1, h2, h3, h5, h6, h9⟩ := hG q t
      simp only [hgq]
      refine ⟨by rw [hfar 1 (by norm_num)]; exact h1, by rw [hfar 2 (by norm_num)]; exact h2,
        by rw [hfar 3 (by norm_num)]; exact h3, by rw [hfar 5 (by norm_num)]; exact h5, ?_,
        by rw [hfar 9 (by norm_num)]; exact h9⟩
      rw [hfar 6 (by norm_num), h6, hstp, step_inact b st _ hin]
  · -- still-active elements sit in the first `nAct` slots
    intro q hq
    replace hq : stp (e (g q)) = 1 := hq
    by_cases hqM : q.val < M
    · obtain ⟨-, e2, e3⟩ := hsig q.val hqM 0 (by norm_num)
      set a := (σ ⟨2 * q.val, by omega⟩ : ℕ) / 2
      have hga : g q = Fin.castLE hM ⟨a, e2⟩ := by
        apply Fin.ext; simp only [hg, dif_pos hqM, Fin.coe_castLE]; rfl
      rw [hga] at hq
      have hfa : fK a < n := fK_lt a e2 hq
      rw [← e3]
      set S := (Finset.range M).filter fun a' => fK a' < fK a
      set T := (Finset.range M).filter fun a' => fK a' < n
      have hST : S ⊂ T := by
        rw [Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [S, T, Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, by omega⟩)]
        exact ⟨a, by simp [T, e2, hfa], by simp [S]⟩
      have hT : T.card ≤ nAct stp := by
        unfold nAct
        refine Finset.card_le_card_of_injOn
          (fun a' => if h : a' < M then e (Fin.castLE hM ⟨a', h⟩) else e (Fin.castLE hM ⟨0, by omega⟩))
          ?_ ?_
        · intro a' ha'
          simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha'
          simp only [dif_pos ha'.1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          by_contra hc
          have := fK_ge a' ha'.1 hc; omega
        · intro a' ha' a'' ha'' hE
          simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha' ha''
          simp only [dif_pos ha'.1, dif_pos ha''.1] at hE
          have := he hE; simpa using congrArg Fin.val this
      have := Finset.card_lt_card hST
      show S.card < nAct stp; omega
    · exfalso
      have hgq : g q = q := by simp only [hg, dif_neg hqM]
      rw [hgq] at hq
      exact hqM (hA q (step_active b hq))
  · intro a ha
    unfold roundC; simp only [runD_append]
    have ha' : a < d ∨ d + 16 * (2 * M) ≤ a := by omega
    change m4 a = mem a
    rw [s4fr _ ha', m3far _ ha', F2 _ ha', m1far _ ha']

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkShrinkD =====
section

/-! # OblivRAMLib2.CkShrinkD — the shrinking peeling schedule

`roundsC d n B s R`: rounds `i < R`, round `i` on the first `Mof n s i = min n (n/2^i + 2s)` slots.
`rounds_spec`: if every set of active elements satisfies `|F| ≤ |bins F| + s`, after `R` rounds
the records hold `iter b R st0` (in some arrangement) with every active element in the first
`nAct` slots. `finC`: sort the records back by `2·index + side` and re-index; `shrink_spec`:
`LevInv` for `iter b R st0`. Cost `O(n log n + s R log n)`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

def Mof (n s i : ℕ) : ℕ := min n (n / 2 ^ i + 2 * s)

noncomputable def roundsC (d n B s : ℕ) : ℕ → Circuit (Word w)
  | 0 => []
  | R + 1 => roundsC d n B s R ++ roundC d n B (Mof n s R)

theorem det_roundsC (d n B s : ℕ) : ∀ R, (roundsC (w := w) d n B s R).Deterministic
  | 0 => fun g hg => by simp [roundsC] at hg
  | R + 1 => det_append (det_roundsC d n B s R) (det_roundC _ _ _ _)

theorem arity_roundsC (d n B s : ℕ) : ∀ R, (roundsC (w := w) d n B s R).MaxArity 8
  | 0 => fun g hg => by simp [roundsC] at hg
  | R + 1 => arity_append (arity_roundsC d n B s R) (arity_roundC _ _ _ _)

theorem sum_div_pow (n : ℕ) : ∀ R, (∑ i ∈ Finset.range R, n / 2 ^ i) + 2 * (n / 2 ^ R) ≤ 2 * n
  | 0 => by simp
  | R + 1 => by
    have ih := sum_div_pow n R
    rw [Finset.sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

theorem sum_Mof (n s R : ℕ) : ∑ i ∈ Finset.range R, Mof n s i ≤ 2 * n + 2 * s * R := by
  have h1 : ∑ i ∈ Finset.range R, Mof n s i ≤ ∑ i ∈ Finset.range R, (n / 2 ^ i + 2 * s) :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [Finset.sum_add_distrib] at h1
  have h2 := sum_div_pow n R
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have h3 : R * (2 * s) = 2 * s * R := by ring
  omega

theorem cost_roundsC (d n B s : ℕ) : ∀ R, (roundsC (w := w) d n B s R).cost ≤
    (3 * 10 ^ 66 * Nat.clog 2 (2 * n) + 64) * (2 * ∑ i ∈ Finset.range R, Mof n s i)
  | 0 => by simp [roundsC, cost_nil]
  | R + 1 => by
    simp only [roundsC, cost_append, Finset.sum_range_succ]
    have ih := cost_roundsC d n B s R
    have h := cost_roundC (w := w) d n B (Mof n s R)
    have hM : Mof n s R ≤ n := min_le_left _ _
    have hc : Nat.clog 2 (2 * Mof n s R) ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (by omega)
    have : 3 * (10 ^ 66 * (2 * Mof n s R) * Nat.clog 2 (2 * Mof n s R)) + 64 * (2 * Mof n s R) ≤
        (3 * 10 ^ 66 * Nat.clog 2 (2 * n) + 64) * (2 * Mof n s R) := by
      have := Nat.mul_le_mul_left (3 * 10 ^ 66 * (2 * Mof n s R)) hc
      nlinarith
    nlinarith

theorem iter_succ' {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (R : ℕ) :
    iter b (R + 1) st = step b (iter b R st) := by
  unfold iter; rw [Function.iterate_succ_apply']

theorem iter_active {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) :
    ∀ R i, iter b R st i = 1 → st i = 1
  | 0, _, h => h
  | R + 1, i, h => by
    rw [iter_succ'] at h; exact iter_active b st R i (step_active b h)

theorem iter_le3' {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (h : ∀ i, st i ≤ 3) :
    ∀ R i, iter b R st i ≤ 3
  | 0, i => h i
  | R + 1, i => by rw [iter_succ']; exact step_le3' b _ (iter_le3' b st h R) i

theorem nAct_le {n : ℕ} (st : Fin n → ℕ) : nAct st ≤ n := by
  unfold nAct; exact (Finset.card_filter_le _ _).trans (by simp)

theorem nAct_bound {n : ℕ} (b : Fin n → Fin 2 → ℕ) (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s) :
    ∀ R, nAct (iter b R st) ≤ n / 2 ^ R + 2 * s
  | 0 => by have := nAct_le st; simp [iter]; omega
  | R + 1 => by
    have ih := nAct_bound b s st hG R
    have hs := step_nAct b s (iter b R st)
      (fun F hF => hG F (fun i hi => iter_active b st R i (hF i hi)))
    rw [iter_succ', pow_succ, ← Nat.div_div_eq_div_mul]
    omega

theorem nAct_Mof {n : ℕ} (b : Fin n → Fin 2 → ℕ) (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s) (R : ℕ) :
    nAct (iter b R st) ≤ Mof n s R :=
  le_min (nAct_le _) (nAct_bound b s st hG R)

theorem rounds_spec {n : ℕ} (d B s : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s)
    (e : Fin n → Fin n) (he : Function.Injective e) (mem : ℕ → Word w)
    (h0 : GRec d K V b st e mem) :
    ∀ R, ∃ e' : Fin n → Fin n, Function.Injective e' ∧
      GRec d K V b (iter b R st) e' (runD (roundsC d n B s R) mem) ∧
      ActIn (iter b R st) e' (Mof n s R) ∧
      ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (roundsC d n B s R) mem a = mem a
  | 0 => ⟨e, he, h0, fun q _ => by
      have := q.2; simp only [Mof, pow_zero, Nat.div_one]; omega, fun _ _ => rfl⟩
  | R + 1 => by
    obtain ⟨e1, he1, g1, a1, f1⟩ := rounds_spec d B s hw hB K V b hb st hst hG e he mem h0 R
    obtain ⟨e2, he2, g2, a2, f2⟩ := round_spec (w := w) d B (Mof n s R) hw hB K V b hb
      (iter b R st) (iter_le3' b st hst R) e1 he1 (min_le_left _ _) _ g1 a1
    refine ⟨e2, he2, ?_, ?_, ?_⟩
    · simp only [roundsC, runD_append]; rw [iter_succ']; exact g2
    · intro q hq
      rw [iter_succ'] at hq
      have := a2 q hq
      have hb2 := nAct_Mof b s st hG (R + 1)
      rw [iter_succ'] at hb2
      omega
    · intro a ha
      simp only [roundsC, runD_append]; rw [f2 a ha, f1 a ha]

/-! ### Sorting back -/

/-- Final key: `2 · index + side`. -/
noncomputable def fkC (d n : ℕ) : Circuit (Word w) :=
  wpass d 0 (2 * n) (fun p => [cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val))

noncomputable def finC (d n : ℕ) : Circuit (Word w) := fkC d n ++ sortR d (2 * n) ++ idxC d n

theorem det_finC (d n : ℕ) : (finC (w := w) d n).Deterministic := by
  unfold finC fkC idxC
  repeat' first | apply det_append | apply det_wpass | apply det_sortR

theorem arity_finC (d n : ℕ) : (finC (w := w) d n).MaxArity 8 := by
  unfold finC fkC idxC
  repeat' first | apply arity_append | apply arity_sortR
  all_goals (apply arity_wpass; intro p; simp)

theorem cost_finC (d n : ℕ) : (finC (w := w) d n).cost ≤
    10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 16 * (2 * n) := by
  unfold finC fkC idxC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val)) (fun p => by simp)
  have h2 := cost_sortR (w := w) d (2 * n)
  have h3 := cost_wpass (w := w) d 4 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (fun p => by simp)
  omega

theorem rkS_perm {n : ℕ} (e : Fin n → Fin n) (he : Function.Injective e) (q : ℕ) (hq : q < n) :
    rkS n (fun a => if h : a < n then (e ⟨a, h⟩ : ℕ) else 0) q = e ⟨q, hq⟩ := by
  classical
  unfold rkS
  rw [← Finset.card_range (e ⟨q, hq⟩ : ℕ)]
  have hbij : Function.Bijective e := (Finite.injective_iff_bijective).1 he
  apply Finset.card_bij (fun a ha => (e ⟨a, Finset.mem_range.1 (Finset.mem_filter.1 ha).1⟩ : ℕ))
  · intro a ha
    have h := Finset.mem_filter.1 ha
    have ha' := Finset.mem_range.1 h.1
    have h2 := h.2
    simp only [dif_pos ha', dif_pos hq] at h2
    exact Finset.mem_range.2 h2
  · intro a ha a' ha' hE
    have := he (Fin.ext hE)
    simpa using congrArg Fin.val this
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    obtain ⟨a, ha⟩ := hbij.2 ⟨r, by have := (e ⟨q, hq⟩).2; omega⟩
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 a.2, ?_⟩, by simp [ha]⟩
    simp only [dif_pos a.2, dif_pos hq]
    rw [ha]; exact hr'

theorem fin_spec {n : ℕ} (d : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ)
    (e : Fin n → Fin n) (he : Function.Injective e) (mem : ℕ → Word w)
    (hG : GRec d K V b st e mem) :
    LevInv d K V b st (runD (finC d n) mem) ∧
      ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (finC d n) mem a = mem a := by
  classical
  -- keys
  set m1 := runD (fkC (w := w) d n) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 0 (2 * n) (fun p => [cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * (l.getD 0 gz).val + (l.getD 1 gz).val)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← fkC, ← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a1
  have m1o : ∀ p c, 0 < c → c < 16 → m1 (cl d p c) = mem (cl d p c) := fun p c hc hc' =>
    f1 _ (fun p' _ h => by have := cl_inj (by norm_num) hc' h; omega)
  have m1far : ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → m1 a = mem a := fun a ha =>
    f1 _ (fun p hp h => by unfold cl at h; omega)
  set f : ℕ → ℕ := fun a => if h : a < n then (e ⟨a, h⟩ : ℕ) else 0 with hf
  have finj : ∀ a a', a < n → a' < n → f a = f a' → a = a' := by
    intro a a' ha ha' hE
    simp only [hf, dif_pos ha, dif_pos ha'] at hE
    have := he (Fin.ext hE); simpa using congrArg Fin.val this
  have key1 : ∀ p, p < 2 * n → (m1 (cl d p 0)).val = 2 * f (p / 2) + p % 2 := by
    intro p hp
    obtain ⟨q, t, rfl⟩ := pos_split hp
    obtain ⟨h1, -, -, -, -, h9⟩ := hG q t
    rw [a1 _ hp, h9, h1]
    have hq2 : (2 * (q : ℕ) + t) / 2 = q := by have := t.2; omega
    have ht2 : (2 * (q : ℕ) + t) % 2 = t := by have := t.2; omega
    rw [hq2, ht2]
    simp only [hf, dif_pos q.2]
    have hel := (e q).2
    have ht := t.2
    rw [wN_val (show ((e q : ℕ)) < 2 ^ w by omega), wN_val (show (t : ℕ) < 2 ^ w by omega)]
    exact wN_val (by omega)
  -- sort
  set m2 := runD (sortR (w := w) d (2 * n)) m1 with hm2
  obtain ⟨σ, s2rec, s2mono, s2fr⟩ := sortR_spec d (2 * n) m1
  rw [← hm2] at s2rec s2mono s2fr
  set x : ℕ → ℕ := fun p => 2 * f (p / 2) + p % 2 with hx
  set y : ℕ → ℕ := fun q => (m2 (cl d q 0)).val with hy
  have yx : ∀ q : Fin (2 * n), y q = x (σ q) := by
    intro q; simp only [hy, hx]; rw [sortR_word s2rec q 0 (by norm_num), key1 _ (σ q).2]
  have ym : Mono (2 * n) y := by
    intro a c hac hc; have := s2mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m2 (cl d a 0)).val ≤ (m2 (cl d c 0)).val
    simpa [recR, cl] using this
  have xinj : ∀ a c, a < 2 * n → c < 2 * n → x a = x c → a = c := by
    intro a c ha hc hE
    simp only [hx] at hE
    have h1 : f (a / 2) = f (c / 2) := by omega
    have h2 := finj _ _ (by omega) (by omega) h1
    omega
  have hrank : ∀ q : Fin (2 * n), rnk (2 * n) x (σ q) = q := sort_rank σ yx ym xinj
  -- output record `2i + t` holds element `i`, side `t`
  have hout : ∀ (i : Fin n) (t : Fin 2), ∃ q : Fin n,
      (σ ⟨2 * i + t, by have := i.2; have := t.2; omega⟩ : ℕ) = 2 * q + t ∧ e q = i := by
    intro i t
    obtain ⟨q, u, hq⟩ := pos_split (σ ⟨2 * i + t, by have := i.2; have := t.2; omega⟩).2
    have r1 := hrank ⟨2 * i + t, by have := i.2; have := t.2; omega⟩
    have hr := rkS_perm e he q q.2
    unfold rkS at hr; rw [← hf] at hr
    rw [hq, pair_rank f finj q u q.2 u.2, hr] at r1
    simp only at r1
    refine ⟨q, ?_, ?_⟩
    · rw [hq]; have := t.2; have := u.2; omega
    · apply Fin.ext; simp only [Fin.eta] at r1; have := t.2; have := u.2; omega
  -- re-index
  set m3 := runD (idxC (w := w) d n) m2 with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 4 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (by norm_num) (fun p p' _ _ => by simp) m2
  rw [← idxC, ← hm3] at a3 f3
  have m3o : ∀ p c, c < 16 → c ≠ 4 → m3 (cl d p c) = m2 (cl d p c) := fun p c hc hc' =>
    f3 _ (fun p' _ h => by have := cl_inj (by norm_num) hc h; omega)
  have m3far : ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → m3 a = m2 a := fun a ha =>
    f3 _ (fun p hp h => by unfold cl at h; omega)
  have hrun : runD (finC d n) mem = m3 := by
    unfold finC; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨fun i t => ?_, fun a ha => by rw [m3far a ha, s2fr a ha, m1far a ha]⟩
  obtain ⟨q, hq, hqe⟩ := hout i t
  have hpos : 2 * (i : ℕ) + t < 2 * n := by have := i.2; have := t.2; omega
  have hw2 : ∀ c, 0 < c → c < 16 → c ≠ 4 →
      m3 (cl d (2 * i + t) c) = mem (cl d (2 * q + t) c) := by
    intro c hc hc' hc4
    rw [m3o _ _ hc' hc4]
    have := sortR_word s2rec ⟨2 * i + t, hpos⟩ c hc'
    simp only at this
    rw [this, hq, m1o _ _ hc hc']
  obtain ⟨h1, h2, h3, h5, h6, -⟩ := hG q t
  rw [hqe] at h2 h3 h5 h6
  refine ⟨by rw [hw2 1 (by norm_num) (by norm_num) (by norm_num)]; exact h1,
    by rw [hw2 2 (by norm_num) (by norm_num) (by norm_num)]; exact h2,
    by rw [hw2 3 (by norm_num) (by norm_num) (by norm_num)]; exact h3, ?_,
    by rw [hw2 5 (by norm_num) (by norm_num) (by norm_num)]; exact h5,
    by rw [hw2 6 (by norm_num) (by norm_num) (by norm_num)]; exact h6⟩
  rw [a3 _ hpos]; congr 1; have := t.2; omega

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkShrinkE =====
section

/-! # OblivRAMLib2.CkShrinkE — full compaction: the active elements, in index order, in front

`cmpAllC d n = cmpC d n (2n) ++ sortR d (2n)`. `cmp_spec`: afterwards slot `q` is active iff
`q < nAct st`, and the active slots hold the active elements in increasing index order. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

noncomputable def cmpAllC (d n : ℕ) : Circuit (Word w) := cmpC d n (2 * n) ++ sortR d (2 * n)

theorem det_cmpAllC (d n : ℕ) : (cmpAllC (w := w) d n).Deterministic := by
  unfold cmpAllC cmpC
  repeat' first | apply det_append | apply det_wpass | apply det_sortR

theorem arity_cmpAllC (d n : ℕ) : (cmpAllC (w := w) d n).MaxArity 8 := by
  unfold cmpAllC cmpC
  repeat' first | apply arity_append | apply arity_sortR
  all_goals (apply arity_wpass; intro p; simp)

theorem cost_cmpAllC (d n : ℕ) : (cmpAllC (w := w) d n).cost ≤
    10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 8 * (2 * n) := by
  unfold cmpAllC cmpC
  simp only [cost_append]
  have h3 := cost_wpass (w := w) d 0 (2 * n) (fun p => [cl d p 6, cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * ((if l.getD 0 gz = wN w 1 then 0 else n) + (l.getD 1 gz).val) +
      (l.getD 2 gz).val)) (fun p => by simp)
  have h4 := cost_sortR (w := w) d (2 * n)
  omega

/-- The active slots are the first `nAct st`, in increasing element order. -/
def Compact {n : ℕ} (st : Fin n → ℕ) (e : Fin n → Fin n) : Prop :=
  (∀ q : Fin n, st (e q) = 1 ↔ q.val < nAct st) ∧
    ∀ q q' : Fin n, q < q' → q'.val < nAct st → e q < e q'

theorem cmp_spec {n : ℕ} (d : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (e : Fin n → Fin n) (he : Function.Injective e)
    (mem : ℕ → Word w) (hG : GRec d K V b st e mem) :
    ∃ e' : Fin n → Fin n, Function.Injective e' ∧
      GRec d K V b st e' (runD (cmpAllC d n) mem) ∧ Compact st e' ∧
      ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → runD (cmpAllC d n) mem a = mem a := by
  classical
  have hbij : Function.Bijective e := (Finite.injective_iff_bijective).1 he
  set fK : ℕ → ℕ := fun a => if h : a < n then
    (if st (e ⟨a, h⟩) = 1 then 0 else n) + (e ⟨a, h⟩).val else 0 with hfK
  have fK_lt : ∀ a (h : a < n), st (e ⟨a, h⟩) = 1 → fK a = (e ⟨a, h⟩).val := by
    intro a h ha; simp only [hfK, dif_pos h, if_pos ha]; omega
  have fK_ge : ∀ a (h : a < n), st (e ⟨a, h⟩) ≠ 1 → n ≤ fK a := by
    intro a h ha; simp only [hfK, dif_pos h, if_neg ha]; omega
  have fK_inj : ∀ a a', a < n → a' < n → fK a = fK a' → a = a' := by
    intro a a' ha ha' hE
    have hinj : e ⟨a, ha⟩ = e ⟨a', ha'⟩ → a = a' := by
      intro h; have := he h; simpa using congrArg Fin.val this
    apply hinj; apply Fin.ext
    have e1 := (e ⟨a, ha⟩).2
    have e2 := (e ⟨a', ha'⟩).2
    simp only [hfK, dif_pos ha, dif_pos ha'] at hE
    split_ifs at hE <;> omega
  set m3 := runD (cmpC (w := w) d n (2 * n)) mem with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) d 0 (2 * n) (fun p => [cl d p 6, cl d p 9, cl d p 1])
    (fun _ _ l => wN w (2 * ((if l.getD 0 gz = wN w 1 then 0 else n) + (l.getD 1 gz).val) +
      (l.getD 2 gz).val)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) mem
  rw [← cmpC, ← hm3] at a3 f3
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a3
  have m3o : ∀ p c, 0 < c → c < 16 → m3 (cl d p c) = mem (cl d p c) := fun p c hc hc' =>
    f3 _ (fun p' _ h => by have := cl_inj (by norm_num) hc' h; omega)
  have m3far : ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → m3 a = mem a := fun a ha =>
    f3 _ (fun p hp h => by unfold cl at h; omega)
  have key3 : ∀ p, p < 2 * n → (m3 (cl d p 0)).val = 2 * fK (p / 2) + p % 2 := by
    intro p hp
    obtain ⟨q, t, rfl⟩ := pos_split hp
    obtain ⟨h1, -, -, -, h6, h9⟩ := hG q t
    rw [a3 _ hp, h6, h9, h1]
    have hq2 : (2 * (q : ℕ) + t) / 2 = q := by have := t.2; omega
    have ht2 : (2 * (q : ℕ) + t) % 2 = t := by have := t.2; omega
    rw [hq2, ht2]
    have hc3 := code_lt (st (e q)) t (hst _)
    have ht := t.2
    have hel := (e q).2
    simp only [hfK, dif_pos q.2]
    have hiff : wN w (code (st (e q)) t) = wN w 1 ↔ st (e q) = 1 := by
      rw [wN_inj (by omega) (by omega)]; exact code_one _ _ (hst _) ht
    have hv1 : (wN w (e q : ℕ)).val = (e q : ℕ) := wN_val (by omega)
    have hv2 : (wN w (t : ℕ)).val = t := wN_val (by omega)
    by_cases ha : st (e q) = 1
    · rw [if_pos (hiff.2 ha), if_pos ha, hv1, hv2]
      exact wN_val (by omega)
    · rw [if_neg (fun h => ha (hiff.1 h)), if_neg ha, hv1, hv2]
      exact wN_val (by omega)
  set m4 := runD (sortR (w := w) d (2 * n)) m3 with hm4
  obtain ⟨σ, s4rec, s4mono, s4fr⟩ := sortR_spec d (2 * n) m3
  rw [← hm4] at s4rec s4mono s4fr
  set x : ℕ → ℕ := fun p => 2 * fK (p / 2) + p % 2 with hx
  set y : ℕ → ℕ := fun q => (m4 (cl d q 0)).val with hy
  have yx : ∀ q : Fin (2 * n), y q = x (σ q) := by
    intro q; simp only [hy, hx]; rw [sortR_word s4rec q 0 (by norm_num), key3 _ (σ q).2]
  have ym : Mono (2 * n) y := by
    intro a c hac hc; have := s4mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    show (m4 (cl d a 0)).val ≤ (m4 (cl d c 0)).val
    simpa [recR, cl] using this
  have xinj : ∀ a c, a < 2 * n → c < 2 * n → x a = x c → a = c := by
    intro a c ha hc hE
    simp only [hx] at hE
    have h1 : fK (a / 2) = fK (c / 2) := by omega
    have h2 := fK_inj _ _ (by omega) (by omega) h1
    omega
  have hrank : ∀ q : Fin (2 * n), rnk (2 * n) x (σ q) = q := sort_rank σ yx ym xinj
  have hpair : ∀ a u, a < n → u < 2 → rnk (2 * n) x (2 * a + u) = 2 * rkS n fK a + u :=
    fun a u ha hu => pair_rank fK fK_inj a u ha hu
  have hsig : ∀ (q : ℕ) (hq : q < n) (u : ℕ) (hu : u < 2),
      (σ ⟨2 * q + u, by omega⟩ : ℕ) = 2 * ((σ ⟨2 * q, by omega⟩ : ℕ) / 2) + u ∧
      (σ ⟨2 * q, by omega⟩ : ℕ) / 2 < n ∧ rkS n fK ((σ ⟨2 * q, by omega⟩ : ℕ) / 2) = q := by
    intro q hq u hu
    have dec : ∀ v (hv : v < 2), ∃ a, a < n ∧ (σ ⟨2 * q + v, by omega⟩ : ℕ) = 2 * a + v ∧
        rkS n fK a = q := by
      intro v hv
      obtain ⟨a, t, ha⟩ := pos_split (σ ⟨2 * q + v, by omega⟩).2
      have r1 := hrank ⟨2 * q + v, by omega⟩
      rw [ha, hpair a t a.2 t.2] at r1
      simp only at r1
      refine ⟨a, a.2, ?_, by omega⟩
      rw [ha]; omega
    obtain ⟨a0, ha0, e0, r0⟩ := dec 0 (by norm_num)
    obtain ⟨a1', ha1, e1', r1'⟩ := dec u hu
    have := rkS_inj fK fK_inj ha1 ha0 (by rw [r1', r0])
    subst this
    simp only [add_zero] at e0
    refine ⟨by rw [e1', e0]; omega, by rw [e0]; omega, by rw [e0]; simpa using r0⟩
  set g : Fin n → Fin n := fun q =>
    ⟨(σ ⟨2 * q.val, by omega⟩ : ℕ) / 2, (hsig q.val q.2 0 (by norm_num)).2.1⟩ with hg
  have g_rk : ∀ q : Fin n, rkS n fK (g q) = q := fun q => (hsig q.val q.2 0 (by norm_num)).2.2
  have g_inj : Function.Injective g := by
    intro q q' hE
    have r := g_rk q; have r' := g_rk q'
    rw [hE] at r; exact Fin.ext (r.symm.trans r')
  -- active slots and the active count
  set T := (Finset.range n).filter fun a => fK a < n with hT
  have hTcard : T.card = nAct st := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0; simp [hT, nAct]
    apply le_antisymm
    · unfold nAct
      refine Finset.card_le_card_of_injOn
        (fun a => if h : a < n then e ⟨a, h⟩ else e ⟨0, by omega⟩) ?_ ?_
      · intro a ha
        simp only [hT, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha
        simp only [dif_pos ha.1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        by_contra hc; have := fK_ge a ha.1 hc; omega
      · intro a ha a' ha' hE
        simp only [hT, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ha'
        simp only [dif_pos ha.1, dif_pos ha'.1] at hE
        have := he hE; simpa using congrArg Fin.val this
    · unfold nAct
      apply Finset.card_le_card_of_surjOn (fun a => if h : a < n then e ⟨a, h⟩ else e ⟨0, by omega⟩)
      intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨q, hq⟩ := hbij.2 i
      refine ⟨q.val, ?_, ?_⟩
      · simp only [hT, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨q.2, ?_⟩
        have := fK_lt q.val q.2 (by simpa using hq ▸ hi)
        rw [this]; exact (e _).2
      · simp only [dif_pos q.2]; simpa using hq
  have act_iff : ∀ a (h : a < n), st (e ⟨a, h⟩) = 1 ↔ rkS n fK a < nAct st := by
    intro a h
    constructor
    · intro ha
      have hfa : fK a < n := by rw [fK_lt a h ha]; exact (e _).2
      set S := (Finset.range n).filter fun a' => fK a' < fK a
      have hST : S ⊂ T := by
        rw [Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [S, hT, Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, by omega⟩)]
        exact ⟨a, by simp [hT, h, hfa], by simp [S]⟩
      have := Finset.card_lt_card hST
      show S.card < nAct st; omega
    · intro hr
      by_contra ha
      have hfa := fK_ge a h ha
      set S := (Finset.range n).filter fun a' => fK a' < fK a
      have hTS : T ⊆ S := fun x hx => by
        simp only [S, hT, Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, by omega⟩
      have := Finset.card_le_card hTS
      have : S.card < nAct st := hr
      omega
  refine ⟨fun q => e (g q), fun q q' h => g_inj (he h), ?_, ⟨?_, ?_⟩, ?_⟩
  · have hrun : runD (cmpAllC d n) mem = m4 := by
      unfold cmpAllC; simp only [runD_append]; rfl
    rw [hrun]
    intro q t
    obtain ⟨e1, -, -⟩ := hsig q.val q.2 t t.2
    have hpos : 2 * (q : ℕ) + t < 2 * n := by have := t.2; have := q.2; omega
    have hw4 : ∀ c, 0 < c → c < 16 →
        m4 (cl d (2 * q + t) c) = mem (cl d (2 * (g q : ℕ) + t) c) := by
      intro c hc hc'
      have := sortR_word s4rec ⟨2 * q + t, hpos⟩ c hc'
      simp only at this
      rw [this, m3o _ _ hc hc']
      congr 2
    obtain ⟨h1, h2, h3, h5, h6, h9⟩ := hG (g q) t
    exact ⟨by rw [hw4 1 (by norm_num) (by norm_num)]; exact h1,
      by rw [hw4 2 (by norm_num) (by norm_num)]; exact h2,
      by rw [hw4 3 (by norm_num) (by norm_num)]; exact h3,
      by rw [hw4 5 (by norm_num) (by norm_num)]; exact h5,
      by rw [hw4 6 (by norm_num) (by norm_num)]; exact h6,
      by rw [hw4 9 (by norm_num) (by norm_num)]; exact h9⟩
  · intro q
    have := act_iff (g q) (g q).2
    rw [g_rk q] at this
    simpa using this
  · intro q q' hqq hq'
    have a' : st (e (g q')) = 1 := by
      have := (act_iff (g q') (g q').2).2 (by rw [g_rk]; exact hq')
      simpa using this
    have a1 : st (e (g q)) = 1 := by
      have := (act_iff (g q) (g q).2).2 (by rw [g_rk]; omega)
      simpa using this
    have f1 := fK_lt (g q) (g q).2 (by simpa using a1)
    have f2 := fK_lt (g q') (g q').2 (by simpa using a')
    simp only [Fin.eta] at f1 f2
    rcases lt_trichotomy (fK (g q)) (fK (g q')) with hl | hl | hl
    · show (e (g q) : ℕ) < e (g q'); omega
    · have := fK_inj _ _ (g q).2 (g q').2 hl
      have := g_inj (Fin.ext this); rw [this] at hqq; exact absurd hqq (lt_irrefl _)
    · have := rkS_lt fK (g q').2 hl
      rw [g_rk, g_rk] at this
      exact absurd hqq (not_lt.2 (le_of_lt this))
  · intro a ha
    unfold cmpAllC; simp only [runD_append]
    change m4 a = mem a
    rw [s4fr _ ha, m3far _ ha]

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkShrinkF =====
section

/-! # OblivRAMLib2.CkShrinkF — the peeling part of the build: rounds, compaction, active count

`peelC d n B s R M a = w9C ++ roundsC R ++ cmpAllC ++ cntC M a`. `peel_spec`: from `LevInv`
for the initial states (after `initC`), the records hold `iter b R st0` compacted (`Compact`)
and cell `a` holds `min (nAct) M`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

theorem runD_passC_append (gs hs : List (CG (Word w))) (mem : ℕ → Word w) :
    runD (passC (gs ++ hs)) mem = runD (passC hs) (runD (passC gs) mem) := by
  simp only [passC, List.map_append, seqC, List.flatten_append]; rw [runD_append]

/-! ### Accumulator passes -/

def accG (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (j : ℕ) : CG (Word w) :=
  ⟨a, [src j], fun old l => F j old (l.getD 0 gz)⟩

noncomputable def accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    Circuit (Word w) := passC ((List.range K).map (accG a src F))

def accF (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (mem : ℕ → Word w) :
    ℕ → Word w
  | 0 => mem a
  | j + 1 => F j (accF a src F mem j) (mem (src j))

theorem acc_spec (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w)
    (mem : ℕ → Word w) : ∀ K, (∀ j < K, src j ≠ a) →
    runD (accC a src F K) mem a = accF a src F mem K ∧
      ∀ x, x ≠ a → runD (accC a src F K) mem x = mem x
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | K + 1, hsrc => by
    obtain ⟨h1, h2⟩ := acc_spec a src F mem K (fun j hj => hsrc j (by omega))
    unfold accC
    rw [List.range_succ, List.map_append, runD_passC_append, List.map_singleton,
      runD_passC_cons]
    have e0 : ∀ m : ℕ → Word w, runD (passC ([] : List (CG (Word w)))) m = m := fun m => rfl
    rw [e0, runD_cellC]
    unfold accC at h1 h2
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [accG, Function.update_self, List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [h1, h2 _ (hsrc K (by omega))]; rfl
    · simp only [accG]; rw [Function.update_of_ne hx, h2 x hx]

theorem cost_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).cost ≤ 2 * K := by
  have := cost_passC (W := Word w) ((List.range K).map (accG a src F)) (B := 2)
    (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])
  simp only [List.length_map, List.length_range] at this; unfold accC; linarith

theorem det_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).Deterministic := det_passC _

theorem arity_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).MaxArity 8 :=
  arity_passC _ (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])

/-! ### Counting the active slots -/

def cntF : ℕ → Word w → Word w → Word w := fun j old v =>
  wN w ((if j = 0 then 0 else old.val) + (if v = wN w 1 then 1 else 0))

/-- Cell `a` := number of active slots among the first `M`. -/
noncomputable def cntC (d M a : ℕ) : Circuit (Word w) := accC a (fun j => cl d (2 * j) 6) cntF M

theorem cnt_spec {n : ℕ} (d M a : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w) (hM : M ≤ n) (hM1 : 1 ≤ M)
    (ha : a < d ∨ d + 16 * (2 * n) ≤ a)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3)
    (e : Fin n → Fin n) (mem : ℕ → Word w) (hG : GRec d K V b st e mem) (hC : Compact st e) :
    (runD (cntC d M a) mem a).val = min (nAct st) M ∧
      ∀ x, x ≠ a → runD (cntC d M a) mem x = mem x := by
  have hsrc : ∀ j < M, cl d (2 * j) 6 ≠ a := by
    intro j hj h; unfold cl at h; omega
  obtain ⟨h1, h2⟩ := acc_spec a (fun j => cl d (2 * j) 6) cntF mem M hsrc
  refine ⟨?_, h2⟩
  unfold cntC; rw [h1]
  have hn := nAct_le st
  have key : ∀ j, j < M → (accF a (fun j => cl d (2 * j) 6) cntF mem (j + 1)).val =
      min (nAct st) (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp only [accF, cntF, mul_zero, ↓reduceIte, zero_add]
      have hv := (hG ⟨0, by omega⟩ 0).2.2.2.2.1
      simp only [Fin.val_zero, mul_zero, add_zero] at hv
      rw [hv]
      have hiff : wN w (code (st (e ⟨0, by omega⟩)) 0) = wN w 1 ↔ (0 : ℕ) < nAct st := by
        rw [wN_inj (by have := code_lt (st (e ⟨0, by omega⟩)) 0 (hst _); omega) (by omega),
          code_one _ _ (hst _) (by norm_num)]
        exact hC.1 ⟨0, by omega⟩
      by_cases h0 : 0 < nAct st
      · rw [if_pos (hiff.2 h0), wN_val (by omega)]; omega
      · rw [if_neg (fun h => h0 (hiff.1 h)), wN_val (by omega)]; omega
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have e1 : accF a (fun j => cl d (2 * j) 6) cntF mem (j + 1 + 1) =
          cntF (j + 1) (accF a (fun j => cl d (2 * j) 6) cntF mem (j + 1))
            (mem (cl d (2 * (j + 1)) 6)) := rfl
      rw [e1]
      simp only [cntF, if_neg (show j + 1 ≠ 0 by omega)]
      rw [ih']
      have hv := (hG ⟨j + 1, by omega⟩ 0).2.2.2.2.1
      simp only [Fin.val_zero, add_zero] at hv
      rw [hv]
      have hiff : wN w (code (st (e ⟨j + 1, by omega⟩)) 0) = wN w 1 ↔ j + 1 < nAct st := by
        rw [wN_inj (by have := code_lt (st (e ⟨j + 1, by omega⟩)) 0 (hst _); omega) (by omega),
          code_one _ _ (hst _) (by norm_num)]
        exact hC.1 ⟨j + 1, by omega⟩
      by_cases h0 : j + 1 < nAct st
      · rw [if_pos (hiff.2 h0), wN_val (by omega)]; omega
      · rw [if_neg (fun h => h0 (hiff.1 h)), wN_val (by omega)]; omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  exact key M' (by omega)

/-! ### The peeling part of the build -/

noncomputable def w9C (d n : ℕ) : Circuit (Word w) :=
  wpass d 9 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))

noncomputable def peelC (d n B s R M a : ℕ) : Circuit (Word w) :=
  w9C d n ++ roundsC d n B s R ++ cmpAllC d n ++ cntC d M a

theorem det_peelC (d n B s R M a : ℕ) : (peelC (w := w) d n B s R M a).Deterministic :=
  det_append (det_append (det_append (det_wpass _ _ _ _ _) (det_roundsC _ _ _ _ _))
    (det_cmpAllC _ _)) (det_accC _ _ _ _)

theorem arity_peelC (d n B s R M a : ℕ) : (peelC (w := w) d n B s R M a).MaxArity 8 :=
  arity_append (arity_append (arity_append (arity_wpass _ _ _ _ _ (fun p => by simp))
    (arity_roundsC _ _ _ _ _)) (arity_cmpAllC _ _)) (arity_accC _ _ _ _)

theorem cost_peelC (d n B s R M a : ℕ) : (peelC (w := w) d n B s R M a).cost ≤
    8 * (2 * n) + (3 * 10 ^ 66 * Nat.clog 2 (2 * n) + 64) * (2 * (2 * n + 2 * s * R)) +
    (10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 8 * (2 * n)) + 2 * M := by
  unfold peelC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 9 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (fun p => by simp)
  have h2 := cost_roundsC (w := w) d n B s R
  have h2' := sum_Mof n s R
  have h3 := cost_cmpAllC (w := w) d n
  have h4 := cost_accC (w := w) a (fun j => cl d (2 * j) 6) cntF M
  have h5 : (3 * 10 ^ 66 * Nat.clog 2 (2 * n) + 64) * (2 * ∑ i ∈ Finset.range R, Mof n s i) ≤
      (3 * 10 ^ 66 * Nat.clog 2 (2 * n) + 64) * (2 * (2 * n + 2 * s * R)) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold cntC w9C; linarith

theorem peel_spec {n : ℕ} (d B s R M a : ℕ) (hw : 4 * n + 4 ≤ 2 ^ w) (hB : B < 2 ^ w)
    (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < B)
    (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s)
    (hM : M ≤ n) (hM1 : 1 ≤ M) (ha : a < d ∨ d + 16 * (2 * n) ≤ a) (mem : ℕ → Word w)
    (hL : LevInv d K V b st mem) :
    ∃ e : Fin n → Fin n, Function.Injective e ∧
      GRec d K V b (iter b R st) e (runD (peelC d n B s R M a) mem) ∧
      Compact (iter b R st) e ∧
      (runD (peelC d n B s R M a) mem a).val = min (nAct (iter b R st)) M ∧
      ∀ x, (x < d ∨ d + 16 * (2 * n) ≤ x) → x ≠ a → runD (peelC d n B s R M a) mem x = mem x := by
  classical
  set m1 := runD (w9C (w := w) d n) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 9 (2 * n) (fun _ => []) (fun p _ _ => wN w (p / 2))
    (by norm_num) (fun p p' _ _ => by simp) mem
  rw [← w9C, ← hm1] at a1 f1
  have m1o : ∀ p c, c < 16 → c ≠ 9 → m1 (cl d p c) = mem (cl d p c) := fun p c hc hc' =>
    f1 _ (fun p' _ h => by have := cl_inj (by norm_num) hc h; omega)
  have m1far : ∀ x, (x < d ∨ d + 16 * (2 * n) ≤ x) → m1 x = mem x := fun x hx =>
    f1 _ (fun p hp h => by unfold cl at h; omega)
  have hG0 : GRec d K V b st id m1 := by
    intro q t
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := hL q t
    have hp : 2 * (q : ℕ) + t < 2 * n := by have := q.2; have := t.2; omega
    refine ⟨by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h1,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h2,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h3,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h5,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h6, ?_⟩
    rw [a1 _ hp]; simp only [id]; congr 1; have := t.2; omega
  obtain ⟨e2, he2, g2, -, f2⟩ := rounds_spec d B s hw hB K V b hb st hst hG id
    Function.injective_id m1 hG0 R
  set m2 := runD (roundsC (w := w) d n B s R) m1
  obtain ⟨e3, he3, g3, c3, f3⟩ := cmp_spec (w := w) d hw K V b (iter b R st)
    (iter_le3' b st hst R) e2 he2 m2 g2
  set m3 := runD (cmpAllC (w := w) d n) m2
  obtain ⟨c4, f4⟩ := cnt_spec (w := w) d M a hw hM hM1 ha K V b (iter b R st)
    (iter_le3' b st hst R) e3 m3 g3 c3
  have hrun : runD (peelC d n B s R M a) mem = runD (cntC (w := w) d M a) m3 := by
    unfold peelC; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨e3, he3, ?_, c3, c4, fun x hx hxa => ?_⟩
  · intro q t
    have hne : ∀ c, c < 16 → cl d (2 * q + t) c ≠ a := by
      intro c hc h; unfold cl at h; omega
    rw [f4 _ (hne 1 (by norm_num)), f4 _ (hne 2 (by norm_num)), f4 _ (hne 3 (by norm_num)),
      f4 _ (hne 5 (by norm_num)), f4 _ (hne 6 (by norm_num)), f4 _ (hne 9 (by norm_num))]
    exact g3 q t
  · rw [f4 x hxa, f3 x hx, f2 x hx, m1far x hx]

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkExport =====
section

/-! # OblivRAMLib2.CkExport — moving the compacted active elements into the chosen stash slots

Chosen-slot bits `B k` (`k < m`) are in cells `bA + k` with `bA = dS + 16 m`. An array of `m`
16-word records at `dS`: word 1 bit, word 4 slot index, key `k` (chosen) / `m + k` (not); sort;
position `j` takes words 2, 3 of main record `2j`; key := slot index; sort back; write slot `k`
of the stash at `base`: `encElem (some (K, V))` if chosen, zeros otherwise.

`export_spec`: chosen slot `k` receives words 2, 3 of main record `2 · rkB B k`, where
`rkB B k = #{k' < k | B k'}`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel

variable {w : ℕ}

def rkB (B : ℕ → Bool) (k : ℕ) : ℕ := ((Finset.range k).filter fun k' => B k' = true).card

theorem rkB_le (B : ℕ → Bool) (k : ℕ) : rkB B k ≤ k := by
  unfold rkB; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Ranks of a permutation's values. -/
theorem rnk_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) (hp : p < N) :
    rnk N (fun a => if h : a < N then (σ ⟨a, h⟩ : ℕ) else 0) p = σ ⟨p, hp⟩ := by
  classical
  unfold rnk
  rw [← Finset.card_range (σ ⟨p, hp⟩ : ℕ)]
  apply Finset.card_bij (fun a ha => (σ ⟨a, Finset.mem_range.1 (Finset.mem_filter.1 ha).1⟩ : ℕ))
  · intro a ha
    have h := Finset.mem_filter.1 ha
    have ha' := Finset.mem_range.1 h.1
    have h2 := h.2
    simp only [dif_pos ha', dif_pos hp] at h2
    exact Finset.mem_range.2 h2
  · intro a ha a' ha' hE
    have := σ.injective (Fin.ext hE)
    simpa using congrArg Fin.val this
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    refine ⟨σ.symm ⟨r, by have := (σ ⟨p, hp⟩).2; omega⟩, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (σ.symm _).2, ?_⟩, by simp⟩
    simp only [dif_pos (σ.symm _).2, dif_pos hp, Fin.eta, Equiv.apply_symm_apply]
    exact hr'

/-- Stash-write gate `r = 3k + c`. -/
def stG (base dS r : ℕ) : CG (Word w) :=
  ⟨base + r, [cl dS (r / 3) 1, cl dS (r / 3) 2, cl dS (r / 3) 3], fun _ l =>
    if l.getD 0 gz = wN w 1 then
      (if r % 3 = 0 then wN w 1 else if r % 3 = 1 then l.getD 1 gz else l.getD 2 gz)
    else gz⟩

noncomputable def exportC (d dS m base : ℕ) : Circuit (Word w) :=
  wpass dS 1 m (fun k => [dS + 16 * m + k]) (fun _ _ l => l.getD 0 gz) ++
  wpass dS 4 m (fun _ => []) (fun k _ _ => wN w k) ++
  wpass dS 0 m (fun k => [cl dS k 1])
    (fun k _ l => if l.getD 0 gz = wN w 1 then wN w k else wN w (m + k)) ++
  sortR dS m ++
  wpass dS 2 m (fun j => [cl d (2 * j) 2]) (fun _ _ l => l.getD 0 gz) ++
  wpass dS 3 m (fun j => [cl d (2 * j) 3]) (fun _ _ l => l.getD 0 gz) ++
  wpass dS 0 m (fun j => [cl dS j 4]) (fun _ _ l => l.getD 0 gz) ++
  sortR dS m ++
  passC ((List.range (3 * m)).map (stG base dS))

theorem det_exportC (d dS m base : ℕ) : (exportC (w := w) d dS m base).Deterministic := by
  unfold exportC
  repeat' first | apply det_append | apply det_wpass | apply det_sortR | apply det_passC

theorem arity_exportC (d dS m base : ℕ) : (exportC (w := w) d dS m base).MaxArity 8 := by
  unfold exportC
  repeat' first | apply arity_append | apply arity_sortR
  all_goals first
    | (apply arity_wpass; intro p; simp)
    | (apply arity_passC; intro g hg; obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [stG])

theorem cost_exportC (d dS m base : ℕ) : (exportC (w := w) d dS m base).cost ≤
    2 * (10 ^ 66 * m * Nat.clog 2 m) + 60 * m := by
  unfold exportC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) dS 1 m (fun k => [dS + 16 * m + k]) (fun _ _ l => l.getD 0 gz)
    (fun p => by simp)
  have h2 := cost_wpass (w := w) dS 4 m (fun _ => []) (fun k _ _ => wN w k) (fun p => by simp)
  have h3 := cost_wpass (w := w) dS 0 m (fun k => [cl dS k 1])
    (fun k _ l => if l.getD 0 gz = wN w 1 then wN w k else wN w (m + k)) (fun p => by simp)
  have h4 := cost_sortR (w := w) dS m
  have h5 := cost_wpass (w := w) dS 2 m (fun j => [cl d (2 * j) 2]) (fun _ _ l => l.getD 0 gz)
    (fun p => by simp)
  have h6 := cost_wpass (w := w) dS 3 m (fun j => [cl d (2 * j) 3]) (fun _ _ l => l.getD 0 gz)
    (fun p => by simp)
  have h7 := cost_wpass (w := w) dS 0 m (fun j => [cl dS j 4]) (fun _ _ l => l.getD 0 gz)
    (fun p => by simp)
  have h9 := cost_passC (W := Word w) ((List.range (3 * m)).map (stG base dS)) (B := 4)
    (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [stG])
  simp only [List.length_map, List.length_range] at h9
  omega

theorem export_spec (d dS m base : ℕ) (hw : 2 * m + 4 ≤ 2 ^ w) (hb : base + 3 * m ≤ d)
    (hdS : d + 32 * m ≤ dS) (B : ℕ → Bool) (mem : ℕ → Word w)
    (hB : ∀ k < m, mem (dS + 16 * m + k) = wN w (if B k then 1 else 0)) :
    (∀ k < m,
      runD (exportC d dS m base) mem (base + 3 * k) = (if B k then wN w 1 else gz) ∧
      runD (exportC d dS m base) mem (base + 3 * k + 1) =
        (if B k then mem (cl d (2 * rkB B k) 2) else gz) ∧
      runD (exportC d dS m base) mem (base + 3 * k + 2) =
        (if B k then mem (cl d (2 * rkB B k) 3) else gz)) ∧
    ∀ x, (x < base ∨ (base + 3 * m ≤ x ∧ x < dS) ∨ dS + 16 * m ≤ x) →
      runD (exportC d dS m base) mem x = mem x := by
  classical
  have hsm : ∀ a, a ≤ 2 * m + 3 → (wN w a).val = a := fun a ha => wN_val (by omega)
  have h01 : (wN w 0 : Word w) ≠ wN w 1 := by
    intro h; have := congrArg Fin.val h; rw [hsm 0 (by omega), hsm 1 (by omega)] at this
    exact absurd this (by norm_num)
  have hbit : ∀ k, (wN w (if B k then 1 else 0) = wN w 1 ↔ B k = true) := by
    intro k; cases B k <;> simp [h01]
  -- stage 1: bits
  set m1 := runD (wpass (w := w) dS 1 m (fun k => [dS + 16 * m + k]) (fun _ _ l => l.getD 0 gz))
    mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) dS 1 m (fun k => [dS + 16 * m + k])
    (fun _ _ l => l.getD 0 gz) (by norm_num) (fun p p' hp _ => by simp [cl]; omega) mem
  rw [← hm1] at a1 f1
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at a1
  -- stage 2: slot indices
  set m2 := runD (wpass (w := w) dS 4 m (fun _ => []) (fun k _ _ => wN w k)) m1 with hm2
  obtain ⟨a2, f2⟩ := wpass_spec (w := w) dS 4 m (fun _ => []) (fun k _ _ => wN w k)
    (by norm_num) (fun p p' _ _ => by simp) m1
  rw [← hm2] at a2 f2
  -- stage 3: keys
  set m3 := runD (wpass (w := w) dS 0 m (fun k => [cl dS k 1])
    (fun k _ l => if l.getD 0 gz = wN w 1 then wN w k else wN w (m + k))) m2 with hm3
  obtain ⟨a3, f3⟩ := wpass_spec (w := w) dS 0 m (fun k => [cl dS k 1])
    (fun k _ l => if l.getD 0 gz = wN w 1 then wN w k else wN w (m + k)) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m2
  rw [← hm3] at a3 f3
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at a3
  -- frames of stages 1-3
  have fS : ∀ x, (x < dS ∨ dS + 16 * m ≤ x) → m3 x = mem x := by
    intro x hx
    rw [f3 x (fun p hp h => by unfold cl at h; omega), f2 x (fun p hp h => by unfold cl at h; omega),
      f1 x (fun p hp h => by unfold cl at h; omega)]
  have w31 : ∀ k < m, m3 (cl dS k 1) = wN w (if B k then 1 else 0) := by
    intro k hk
    rw [f3 _ (fun p _ h => by have := cl_inj (by norm_num) (by norm_num) h; omega),
      f2 _ (fun p _ h => by have := cl_inj (by norm_num) (by norm_num) h; omega), a1 k hk, hB k hk]
  have w34 : ∀ k < m, m3 (cl dS k 4) = wN w k := by
    intro k hk
    rw [f3 _ (fun p _ h => by have := cl_inj (by norm_num) (by norm_num) h; omega), a2 k hk]
  set x : ℕ → ℕ := fun k => if B k then k else m + k with hx
  have key3 : ∀ k < m, (m3 (cl dS k 0)).val = x k := by
    intro k hk
    rw [a3 k hk, f2 _ (fun p _ h => by have := cl_inj (by norm_num) (by norm_num) h; omega),
      a1 k hk, hB k hk]
    simp only [hx]
    by_cases hk' : B k = true
    · rw [if_pos ((hbit k).2 hk'), if_pos hk', hsm k (by omega)]
    · rw [if_neg (fun h => hk' ((hbit k).1 h)), if_neg hk', hsm _ (by omega)]
  -- stage 4: sort by key
  set m4 := runD (sortR (w := w) dS m) m3 with hm4
  obtain ⟨σ, s4rec, s4mono, s4fr⟩ := sortR_spec dS m m3
  rw [← hm4] at s4rec s4mono s4fr
  have yx : ∀ j : Fin m, (fun q => (m4 (cl dS q 0)).val) j = x (σ j) := by
    intro j; simp only; rw [sortR_word s4rec j 0 (by norm_num), key3 _ (σ j).2]
  have ym : Mono m (fun q => (m4 (cl dS q 0)).val) := by
    intro a c hac hc; have := s4mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    simpa [recR, cl] using this
  have xinj : ∀ a c, a < m → c < m → x a = x c → a = c := by
    intro a c ha hc hE; simp only [hx] at hE; split_ifs at hE <;> omega
  have hrank : ∀ j : Fin m, rnk m x (σ j) = j := sort_rank σ yx ym xinj
  have rnkB : ∀ k < m, B k = true → rnk m x k = rkB B k := by
    intro k hk hBk
    unfold rnk rkB
    congr 1
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range, hx, hBk, if_true]
    constructor
    · rintro ⟨h1, h2⟩; split_ifs at h2 with h3
      · exact ⟨h2, h3⟩
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rw [if_pos h2]; exact h1⟩
  -- stages 5-7: fill and re-key
  set m5 := runD (wpass (w := w) dS 2 m (fun j => [cl d (2 * j) 2]) (fun _ _ l => l.getD 0 gz))
    m4 with hm5
  obtain ⟨a5, f5⟩ := wpass_spec (w := w) dS 2 m (fun j => [cl d (2 * j) 2])
    (fun _ _ l => l.getD 0 gz) (by norm_num)
    (fun p p' hp hp' => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m4
  rw [← hm5] at a5 f5
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at a5
  set m6 := runD (wpass (w := w) dS 3 m (fun j => [cl d (2 * j) 3]) (fun _ _ l => l.getD 0 gz))
    m5 with hm6
  obtain ⟨a6, f6⟩ := wpass_spec (w := w) dS 3 m (fun j => [cl d (2 * j) 3])
    (fun _ _ l => l.getD 0 gz) (by norm_num)
    (fun p p' hp hp' => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m5
  rw [← hm6] at a6 f6
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at a6
  set m7 := runD (wpass (w := w) dS 0 m (fun j => [cl dS j 4]) (fun _ _ l => l.getD 0 gz))
    m6 with hm7
  obtain ⟨a7, f7⟩ := wpass_spec (w := w) dS 0 m (fun j => [cl dS j 4])
    (fun _ _ l => l.getD 0 gz) (by norm_num)
    (fun p p' _ _ => by simp only [cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m6
  rw [← hm7] at a7 f7
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at a7
  have m4far : ∀ y, (y < dS ∨ dS + 16 * m ≤ y) → m4 y = mem y := fun y hy => by
    rw [s4fr y hy, fS y hy]
  have w4 : ∀ (j : Fin m) c, c < 16 → m4 (cl dS j c) = m3 (cl dS (σ j) c) :=
    fun j c hc => sortR_word s4rec j c hc
  have w7 : ∀ (j : Fin m), m7 (cl dS j 1) = wN w (if B (σ j) then 1 else 0) ∧
      m7 (cl dS j 2) = mem (cl d (2 * j) 2) ∧ m7 (cl dS j 3) = mem (cl d (2 * j) 3) ∧
      (m7 (cl dS j 0)).val = σ j := by
    intro j
    have o7 : ∀ c, c < 16 → c ≠ 0 → m7 (cl dS j c) = m6 (cl dS j c) := fun c hc hc0 =>
      f7 _ (fun p _ h => by have := cl_inj (by norm_num) hc h; omega)
    have o6 : ∀ c, c < 16 → c ≠ 3 → m6 (cl dS j c) = m5 (cl dS j c) := fun c hc hc0 =>
      f6 _ (fun p _ h => by have := cl_inj (by norm_num) hc h; omega)
    have o5 : ∀ c, c < 16 → c ≠ 2 → m5 (cl dS j c) = m4 (cl dS j c) := fun c hc hc0 =>
      f5 _ (fun p _ h => by have := cl_inj (by norm_num) hc h; omega)
    have hrec : ∀ c, c < 2 → mem (cl d (2 * j) (c + 2)) = m4 (cl d (2 * j) (c + 2)) := by
      intro c hc; rw [m4far _ (Or.inl (by unfold cl; have := j.2; omega))]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [o7 1 (by norm_num) (by norm_num), o6 1 (by norm_num) (by norm_num),
        o5 1 (by norm_num) (by norm_num), w4 j 1 (by norm_num), w31 _ (σ j).2]
    · rw [o7 2 (by norm_num) (by norm_num), o6 2 (by norm_num) (by norm_num), a5 _ j.2]
      exact (hrec 0 (by norm_num)).symm
    · rw [o7 3 (by norm_num) (by norm_num), a6 _ j.2,
        f5 _ (fun p _ h => by unfold cl at h; have := j.2; omega)]
      exact (hrec 1 (by norm_num)).symm
    · rw [a7 _ j.2, o6 4 (by norm_num) (by norm_num), o5 4 (by norm_num) (by norm_num),
        w4 j 4 (by norm_num), w34 _ (σ j).2, hsm _ (by have := (σ j).2; omega)]
  -- stage 8: sort back by slot index
  set m8 := runD (sortR (w := w) dS m) m7 with hm8
  obtain ⟨τ, s8rec, s8mono, s8fr⟩ := sortR_spec dS m m7
  rw [← hm8] at s8rec s8mono s8fr
  set x' : ℕ → ℕ := fun a => if h : a < m then (σ ⟨a, h⟩ : ℕ) else 0 with hx'
  have yx' : ∀ k : Fin m, (fun q => (m8 (cl dS q 0)).val) k = x' (τ k) := by
    intro k; simp only; rw [sortR_word s8rec k 0 (by norm_num), (w7 (τ k)).2.2.2]
    simp only [hx', dif_pos (τ k).2, Fin.eta]
  have ym' : Mono m (fun q => (m8 (cl dS q 0)).val) := by
    intro a c hac hc; have := s8mono ⟨a, by omega⟩ ⟨c, hc⟩ hac
    simpa [recR, cl] using this
  have xinj' : ∀ a c, a < m → c < m → x' a = x' c → a = c := by
    intro a c ha hc hE; simp only [hx', dif_pos ha, dif_pos hc] at hE
    have := σ.injective (Fin.ext hE); simpa using congrArg Fin.val this
  have hrank' : ∀ k : Fin m, rnk m x' (τ k) = k := sort_rank τ yx' ym' xinj'
  have hστ : ∀ k : Fin m, σ (τ k) = k := by
    intro k; have := hrank' k
    rw [hx', rnk_perm σ _ (τ k).2] at this
    exact Fin.ext (by simpa using this)
  have hτ : ∀ k : Fin m, (τ k : ℕ) = rnk m x k := by
    intro k; have := hrank (τ k); rw [hστ] at this; exact this.symm
  have w8 : ∀ k : Fin m, m8 (cl dS k 1) = wN w (if B k then 1 else 0) ∧
      m8 (cl dS k 2) = mem (cl d (2 * rnk m x k) 2) ∧ m8 (cl dS k 3) = mem (cl d (2 * rnk m x k) 3) := by
    intro k
    obtain ⟨b1, b2, b3, -⟩ := w7 (τ k)
    rw [hστ] at b1
    exact ⟨by rw [sortR_word s8rec k 1 (by norm_num)]; exact b1,
      by rw [sortR_word s8rec k 2 (by norm_num), b2, hτ],
      by rw [sortR_word s8rec k 3 (by norm_num), b3, hτ]⟩
  -- stage 9: stash writes
  obtain ⟨a9, f9⟩ := pass_range (3 * m) (stG (w := w) base dS)
    (fun r r' _ _ h => by simp only [stG] at h; omega)
    (fun r r' hr hr' => by simp only [stG, cl, List.mem_cons, List.mem_nil_iff, or_false]; omega) m8
  have hrun : runD (exportC d dS m base) mem = runD (passC ((List.range (3 * m)).map (stG base dS))) m8 := by
    unfold exportC; simp only [runD_append]; rfl
  rw [hrun]
  have m8far : ∀ y, (y < dS ∨ dS + 16 * m ≤ y) → m8 y = mem y := fun y hy => by
    have g7 : m7 y = m6 y := f7 y (fun p hp h => by unfold cl at h; omega)
    have g6 : m6 y = m5 y := f6 y (fun p hp h => by unfold cl at h; omega)
    have g5 : m5 y = m4 y := f5 y (fun p hp h => by unfold cl at h; omega)
    rw [s8fr y hy, g7, g6, g5, m4far y hy]
  refine ⟨fun k hk => ?_, fun y hy => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := w8 ⟨k, hk⟩
    simp only at b1 b2 b3
    have e0 := a9 (3 * k) (by omega)
    have e1 := a9 (3 * k + 1) (by omega)
    have e2 := a9 (3 * k + 2) (by omega)
    have d0 : 3 * k / 3 = k := by omega
    have d1 : (3 * k + 1) / 3 = k := by omega
    have d2 : (3 * k + 2) / 3 = k := by omega
    simp only [stG, d0, d1, d2, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, b1, b2, b3] at e0 e1 e2
    simp only [show 3 * k % 3 = 0 by omega, show (3 * k + 1) % 3 = 1 by omega,
      show (3 * k + 2) % 3 = 2 by omega, if_true, show (1 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false] at e0 e1 e2
    by_cases hBk : B k = true
    · rw [if_pos ((hbit k).2 hBk)] at e0 e1 e2
      rw [rnkB k hk hBk] at e1 e2
      simp only [hBk, if_true]
      exact ⟨by simpa using e0, e1, e2⟩
    · rw [if_neg (fun h => hBk ((hbit k).1 h))] at e0 e1 e2
      simp only [hBk, if_false]
      exact ⟨by simpa using e0, e1, e2⟩
  · have hy' : y < dS ∨ dS + 16 * m ≤ y := by omega
    rw [f9 y (fun r hr h => by simp only [stG] at h; omega), m8far y hy']

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkTail =====
section

/-! # OblivRAMLib2.CkTail — after the export: deactivate, sort back, place with no internal stash

`tailC d n P T0 = deacC d n ++ finC d n ++ placeC d n P 0 T0`. `tail_spec`: the table at `T0`
represents the input with the (exported) active elements removed (`dropA`). -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel OblivRAMLib.CkPlace OblivRAMLib.CkBuild

variable {w : ℕ}

/-- Active states become dummies. -/
def dz {n : ℕ} (st : Fin n → ℕ) : Fin n → ℕ := fun i => if st i = 1 then 0 else st i

/-- The input without the active elements. -/
def dropA {n : ℕ} (st : Fin n → ℕ) (X : Fin n → OblivHT.Elem w) : Fin n → OblivHT.Elem w :=
  fun i => if st i = 1 then none else X i

noncomputable def deacC (d n : ℕ) : Circuit (Word w) :=
  wpass d 6 (2 * n) (fun _ => []) (fun _ old _ => if old = wN w 1 then wN w 0 else old)

noncomputable def tailC (d n P T0 : ℕ) : Circuit (Word w) :=
  deacC d n ++ finC d n ++ placeC d n P 0 T0

theorem det_tailC (d n P T0 : ℕ) : (tailC (w := w) d n P T0).Deterministic :=
  det_append (det_append (det_wpass _ _ _ _ _) (det_finC _ _)) (det_placeC _ _ _ _ _)

theorem arity_tailC (d n P T0 : ℕ) : (tailC (w := w) d n P T0).MaxArity 8 :=
  arity_append (arity_append (arity_wpass _ _ _ _ _ (fun p => by simp)) (arity_finC _ _))
    (arity_placeC _ _ _ _ _)

theorem cost_tailC (d n P T0 : ℕ) : (tailC (w := w) d n P T0).cost ≤
    8 * (2 * n) + (10 ^ 66 * (2 * n) * Nat.clog 2 (2 * n) + 16 * (2 * n)) +
    (14 * (10 ^ 66 * (2 * n + P) * Nat.clog 2 (2 * n + P)) + 210 * (2 * n + P)) := by
  unfold tailC deacC
  simp only [cost_append]
  have h1 := cost_wpass (w := w) d 6 (2 * n) (fun _ => [])
    (fun _ old _ => if old = wN w 1 then wN w 0 else old) (fun p => by simp)
  have h2 := cost_finC (w := w) d n
  have h3 := cost_placeC (w := w) d n P 0 T0
  omega

theorem inv_dz {n : ℕ} (b : Fin n → Fin 2 → ℕ) (st : Fin n → ℕ) (h : Inv b st) : Inv b (dz st) := by
  classical
  intro v
  have hh : hold b (dz st) v = hold b st v := by
    unfold hold; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold held dz
    split_ifs with h1 <;> simp [h1]
  have hd : deg b (dz st) v = 0 := by
    unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, t⟩ - ⟨h1, -⟩
    unfold dz at h1; split_ifs at h1 <;> omega
  rw [hh, hd]; exact ⟨(h v).1, fun _ => rfl⟩

theorem nAct_dz {n : ℕ} (st : Fin n → ℕ) : nAct (dz st) = 0 := by
  unfold nAct; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h; unfold dz at h; split_ifs at h <;> omega

theorem tail_spec {n : ℕ} (d P T0 : ℕ) (hw : 4 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w)
    (hP : 0 < P) (hd : T0 + 4 * (6 * P + 3) ≤ d)
    (X : Fin n → OblivHT.Elem w) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ)
    (hb : ∀ i t, b i t < 2 * P) (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (hI : Inv b st)
    (hX0 : ∀ i, st i = 0 → X i = none) (hX1 : ∀ i, st i ≠ 0 → X i = some (K i, V i))
    (e : Fin n → Fin n) (he : Function.Injective e)
    (mem : ℕ → Word w) (hG : GRec d K V b st e mem)
    (hscr : ∀ z < 3, mem (T0 + 4 * (6 * P + z)) ≠ wN w 1) :
    TabRep T0 (2 * P) 0 (dropA st X) b (runD (tailC d n P T0) mem) ∧
    ∀ a, (a < T0 ∨ d + 16 * (2 * n + P) ≤ a) → runD (tailC d n P T0) mem a = mem a := by
  classical
  set m1 := runD (deacC (w := w) d n) mem with hm1
  obtain ⟨a1, f1⟩ := wpass_spec (w := w) d 6 (2 * n) (fun _ => [])
    (fun _ old _ => if old = wN w 1 then wN w 0 else old) (by norm_num) (fun p p' _ _ => by simp) mem
  rw [← deacC, ← hm1] at a1 f1
  have m1o : ∀ p c, c < 16 → c ≠ 6 → m1 (cl d p c) = mem (cl d p c) := fun p c hc hc' =>
    f1 _ (fun p' _ h => by have := cl_inj (by norm_num) hc h; omega)
  have m1far : ∀ a, (a < d ∨ d + 16 * (2 * n) ≤ a) → m1 a = mem a := fun a ha =>
    f1 _ (fun p hp h => by unfold cl at h; omega)
  have hG1 : GRec d K V b (dz st) e m1 := by
    intro q t
    obtain ⟨h1, h2, h3, h5, h6, h9⟩ := hG q t
    have hp : 2 * (q : ℕ) + t < 2 * n := by have := q.2; have := t.2; omega
    refine ⟨by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h1,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h2,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h3,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h5, ?_,
      by rw [m1o _ _ (by norm_num) (by norm_num)]; exact h9⟩
    rw [a1 _ hp, h6]
    have hc3 := code_lt (st (e q)) t (hst _)
    have hiff : wN w (code (st (e q)) t) = wN w 1 ↔ st (e q) = 1 := by
      rw [wN_inj (by omega) (by omega)]; exact code_one _ _ (hst _) t.2
    unfold dz
    by_cases ha : st (e q) = 1
    · rw [if_pos (hiff.2 ha), if_pos ha]; simp [code]
    · rw [if_neg (fun h => ha (hiff.1 h)), if_neg ha]
  have hdz3 : ∀ i, dz st i ≤ 3 := fun i => by unfold dz; have := hst i; split_ifs <;> omega
  obtain ⟨L2, F2⟩ := fin_spec (w := w) d (by omega) K V b (dz st) e he m1 hG1
  set m2 := runD (finC (w := w) d n) m1
  obtain ⟨T3, F3⟩ := place_spec (w := w) d P 0 T0 (by omega) hw2 hP (by omega) (by omega)
    (dropA st X) K V b hb (dz st) hdz3 (inv_dz b st hI) (by rw [nAct_dz])
    (fun i h => by
      unfold dropA; unfold dz at h
      split_ifs at h with h1
      · rw [if_pos h1]
      · rw [if_neg h1]; exact hX0 i h)
    (fun i h => by
      unfold dropA; unfold dz at h
      split_ifs at h with h1
      · exact absurd rfl h
      · rw [if_neg h1]; exact hX1 i h)
    m2 L2 (fun z hz => by
      rw [F2 _ (Or.inl (by omega)), m1far _ (Or.inl (by omega))]; exact hscr z hz)
  have hrun : runD (tailC d n P T0) mem = runD (placeC d n P 0 T0) m2 := by
    unfold tailC; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨T3, fun a ha => ?_⟩
  rw [F3 a ha]
  rcases ha with ha | ha
  · rw [F2 a (Or.inl (by omega)), m1far a (Or.inl (by omega))]
  · rw [F2 a (Or.inr (by omega)), m1far a (Or.inr (by omega))]

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkPipe =====
section

/-! # OblivRAMLib2.CkPipe — the two build circuits around the sampler

* `b1C d n P s R m a = initC d n ++ peelC d n (2P) s R m a` (before the sampler);
  `b1_spec`: records hold `iter b R st0` compacted, cell `a` the active count (capped at `m`).
* `b2C d n P m = exportC d dS m (3n) ++ tailC d n P T0` (after the sampler wrote the bits at
  `bA = dS + 16 m`), with `T0 = 3n + 3m`, `d = T0 + 4(6P+3)`, `dS = d + 16(2n+P)`;
  `b2_spec`: the stash slots hold the chosen-rank active elements, the table represents
  `dropA st X`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel OblivRAMLib.CkPlace OblivRAMLib.CkBuild

variable {w : ℕ}

/-- Initial states: `1` for real elements. -/
def st0X {n : ℕ} (X : Fin n → OblivHT.Elem w) : Fin n → ℕ := fun i => if X i = none then 0 else 1

noncomputable def b1C (d n P s R m a : ℕ) : Circuit (Word w) :=
  initC d n ++ peelC d n (2 * P) s R m a

theorem det_b1C (d n P s R m a : ℕ) : (b1C (w := w) d n P s R m a).Deterministic :=
  det_append (det_initC _ _) (det_peelC _ _ _ _ _ _ _)

theorem arity_b1C (d n P s R m a : ℕ) : (b1C (w := w) d n P s R m a).MaxArity 8 :=
  arity_append (arity_initC _ _) (arity_peelC _ _ _ _ _ _ _)

theorem b1_spec {n : ℕ} (d P s R m a : ℕ) (hw : 4 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w)
    (hm : m ≤ n) (hm1 : 1 ≤ m) (ha : a < d ∨ d + 16 * (2 * n) ≤ a) (hd : 3 * n ≤ d)
    (X : Fin n → OblivHT.Elem w) (b : Fin n → Fin 2 → ℕ) (hb : ∀ i t, b i t < 2 * P)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, X i ≠ none) → F.card ≤ (binsOf b F).card + s)
    (mem : ℕ → Word w)
    (hin : ∀ i : Fin n, mem (3 * i) = OblivHT.encElem (X i) 0 ∧
      mem (3 * i + 1) = OblivHT.encElem (X i) 1 ∧ mem (3 * i + 2) = OblivHT.encElem (X i) 2)
    (hb5 : ∀ (i : Fin n) (t : Fin 2), mem (cl d (2 * i + t) 5) = wN w (b i t)) :
    ∃ e : Fin n → Fin n, Function.Injective e ∧
      GRec d (fun i => mem (3 * i + 1)) (fun i => mem (3 * i + 2)) b (iter b R (st0X X)) e
        (runD (b1C d n P s R m a) mem) ∧
      Compact (iter b R (st0X X)) e ∧
      (runD (b1C d n P s R m a) mem a).val = min (nAct (iter b R (st0X X))) m ∧
      ∀ x, (x < d ∨ d + 16 * (2 * n) ≤ x) → x ≠ a → runD (b1C d n P s R m a) mem x = mem x := by
  classical
  have hone : (wN w 1 : Word w) ≠ OblivRAM.Word.zero w := by
    intro h; have := congrArg Fin.val h
    rw [wN_val (by omega)] at this; simp [OblivRAM.Word.zero] at this
  obtain ⟨I1, If⟩ := init_spec (w := w) (n := n) d hd mem
  set m1 := runD (initC (w := w) d n) mem with hm1def
  have hLev : LevInv d (fun i => mem (3 * i + 1)) (fun i => mem (3 * i + 2)) b (st0X X) m1 := by
    intro i t
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := I1 i t
    refine ⟨a1, a2, a3, a4, by rw [a5, hb5], ?_⟩
    rw [a6, (hin i).1]
    unfold st0X
    rcases hx : X i with _ | ⟨k, v⟩
    · have h0 : OblivHT.encElem (none : OblivHT.Elem w) 0 ≠ wN w 1 := fun h => hone h.symm
      rw [if_neg h0, if_pos rfl]; simp [code]
    · have h1 : OblivHT.encElem (some (k, v)) 0 = wN w 1 := rfl
      rw [if_pos h1, if_neg (by simp)]
      simp only [code]; rw [if_pos (by norm_num)]
  obtain ⟨e, he, g, c, cnt, fr⟩ := peel_spec (w := w) d (2 * P) s R m a (by omega) (by omega)
    _ _ b hb (st0X X) (fun i => by unfold st0X; split_ifs <;> omega)
    (fun F hF => hG F (fun i hi h => by
      have := hF i hi; unfold st0X at this; rw [if_pos h] at this; omega)) hm hm1 ha m1 hLev
  have hrun : runD (b1C d n P s R m a) mem = runD (peelC (w := w) d n (2 * P) s R m a) m1 := by
    unfold b1C; simp only [runD_append]; rfl
  rw [hrun]
  exact ⟨e, he, g, c, cnt, fun x hx hxa => by rw [fr x hx hxa, If x hx]⟩

noncomputable def b2C (d n P m : ℕ) : Circuit (Word w) :=
  exportC d (d + 16 * (2 * n + P)) m (3 * n) ++ tailC d n P (3 * n + 3 * m)

theorem det_b2C (d n P m : ℕ) : (b2C (w := w) d n P m).Deterministic :=
  det_append (det_exportC _ _ _ _) (det_tailC _ _ _ _)

theorem arity_b2C (d n P m : ℕ) : (b2C (w := w) d n P m).MaxArity 8 :=
  arity_append (arity_exportC _ _ _ _) (arity_tailC _ _ _ _)

theorem b2_spec {n : ℕ} (d P m : ℕ) (hw : 4 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w)
    (hP : 0 < P) (hm : m ≤ n) (hdd : 3 * n + 3 * m + 4 * (6 * P + 3) ≤ d)
    (X : Fin n → OblivHT.Elem w) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ)
    (hb : ∀ i t, b i t < 2 * P) (st : Fin n → ℕ) (hst : ∀ i, st i ≤ 3) (hI : Inv b st)
    (hX0 : ∀ i, st i = 0 → X i = none) (hX1 : ∀ i, st i ≠ 0 → X i = some (K i, V i))
    (e : Fin n → Fin n) (he : Function.Injective e) (mem : ℕ → Word w)
    (hG : GRec d K V b st e mem) (hC : Compact st e) (B : ℕ → Bool)
    (hB : ∀ k < m, mem (d + 16 * (2 * n + P) + 16 * m + k) = wN w (if B k then 1 else 0))
    (hBc : ∀ k < m, B k = true → rkB B k < nAct st)
    (hscr : ∀ z < 3, mem (3 * n + 3 * m + 4 * (6 * P + z)) ≠ wN w 1) :
    TabRep (3 * n + 3 * m) (2 * P) 0 (dropA st X) b (runD (b2C d n P m) mem) ∧
    (∀ k (hk : k < m), OblivHT2.readArrAt (3 * n) m (runD (b2C d n P m) mem) ⟨k, hk⟩ =
      if h : B k = true then X (e ⟨rkB B k, lt_of_lt_of_le (hBc k hk h) (nAct_le st)⟩) else none) ∧
    ∀ x, x < 3 * n → runD (b2C d n P m) mem x = mem x := by
  classical
  set dS := d + 16 * (2 * n + P)
  obtain ⟨E1, F1⟩ := export_spec (w := w) d dS m (3 * n) (by omega) (by omega) (by omega) B mem hB
  set m1 := runD (exportC (w := w) d dS m (3 * n)) mem with hm1def
  have hG1 : GRec d K V b st e m1 := by
    intro q t
    have hfar : ∀ c, c < 16 → m1 (cl d (2 * q + t) c) = mem (cl d (2 * q + t) c) := fun c hc =>
      F1 _ (Or.inr (Or.inl ⟨by unfold cl; omega, by unfold cl; have := q.2; have := t.2; omega⟩))
    obtain ⟨h1, h2, h3, h5, h6, h9⟩ := hG q t
    exact ⟨by rw [hfar 1 (by norm_num)]; exact h1, by rw [hfar 2 (by norm_num)]; exact h2,
      by rw [hfar 3 (by norm_num)]; exact h3, by rw [hfar 5 (by norm_num)]; exact h5,
      by rw [hfar 6 (by norm_num)]; exact h6, by rw [hfar 9 (by norm_num)]; exact h9⟩
  obtain ⟨T2, F2⟩ := tail_spec (w := w) d P (3 * n + 3 * m) (by omega) hw2 hP (by omega) X K V b hb
    st hst hI hX0 hX1 e he m1 hG1 (fun z hz => by
      rw [F1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hscr z hz)
  have hrun : runD (b2C d n P m) mem = runD (tailC (w := w) d n P (3 * n + 3 * m)) m1 := by
    unfold b2C; simp only [runD_append]; rfl
  rw [hrun]
  refine ⟨T2, fun k hk => ?_, fun x hx => by
    rw [F2 x (Or.inl (by omega)), F1 x (Or.inl hx)]⟩
  obtain ⟨s0, s1, s2⟩ := E1 k hk
  have c0 : runD (tailC (w := w) d n P (3 * n + 3 * m)) m1 (3 * n + 3 * k) = m1 (3 * n + 3 * k) :=
    F2 _ (Or.inl (by omega))
  have c1 : runD (tailC (w := w) d n P (3 * n + 3 * m)) m1 (3 * n + 3 * k + 1) =
      m1 (3 * n + 3 * k + 1) := F2 _ (Or.inl (by omega))
  have c2 : runD (tailC (w := w) d n P (3 * n + 3 * m)) m1 (3 * n + 3 * k + 2) =
      m1 (3 * n + 3 * k + 2) := F2 _ (Or.inl (by omega))
  unfold OblivHT2.readArrAt OblivHT.decElem
  simp only [Fin.isValue]
  have q0 : (3 * n + 3 * k + ((0 : Fin 3) : ℕ)) = 3 * n + 3 * k := by simp
  have q1 : (3 * n + 3 * k + ((1 : Fin 3) : ℕ)) = 3 * n + 3 * k + 1 := by simp
  have q2 : (3 * n + 3 * k + ((2 : Fin 3) : ℕ)) = 3 * n + 3 * k + 2 := by simp
  rw [q0, q1, q2, c0, c1, c2, s0, s1, s2]
  by_cases hBk : B k = true
  · rw [dif_pos hBk]
    simp only [hBk, if_true]
    set q : Fin n := ⟨rkB B k, lt_of_lt_of_le (hBc k hk hBk) (nAct_le st)⟩
    have hact : st (e q) = 1 := (hC.1 q).2 (hBc k hk hBk)
    have hx := hX1 (e q) (by omega)
    obtain ⟨-, h2, h3, -, -, -⟩ := hG q 0
    simp only [Fin.val_zero, add_zero] at h2 h3
    have e1 : (wN w 1 : Word w) = OblivRAM.Word.ofNat w 1 := rfl
    rw [if_pos e1, h2, h3, hx]
  · rw [dif_neg hBk]
    simp only [hBk, if_false, Bool.false_eq_true]
    have hz : (gz : Word w) ≠ OblivRAM.Word.ofNat w 1 := by
      intro h; have := congrArg Fin.val h
      have hv : (gz : Word w).val = 0 := rfl
      have hv1 : (OblivRAM.Word.ofNat w 1).val = 1 := wN_val (by omega)
      omega
    rw [if_neg hz]

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkSched =====
section

/-! # OblivRAMLib2.CkSched — the number of rounds; equivariance of peeling

* `Rof n s = clog 2 ⌈n/(2s+2)⌉`: after `Rof` rounds at most `min (4(s+1)) n` elements are active
  (`nAct_Rof`), and `s · Rof ≤ n` (`s_Rof_le`), so the shrinking rounds cost `O(n log n)`.
* `iter_perm`: peeling commutes with relabelling the elements. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivRAMLib.CkPeel

def Rof (n s : ℕ) : ℕ := Nat.clog 2 ((n + 2 * s + 1) / (2 * s + 2))

theorem div_Rof (n s : ℕ) : n / 2 ^ Rof n s ≤ 2 * s + 2 := by
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) ((n + 2 * s + 1) / (2 * s + 2))
  set k := (n + 2 * s + 1) / (2 * s + 2) with hk
  have h2 : n ≤ k * (2 * s + 2) := by
    have e1 := Nat.div_add_mod (n + 2 * s + 1) (2 * s + 2)
    have e2 := Nat.mod_lt (n + 2 * s + 1) (show 0 < 2 * s + 2 by omega)
    rw [← hk] at e1
    rw [Nat.mul_comm] at e1
    omega
  have h3 : n ≤ 2 ^ Rof n s * (2 * s + 2) := le_trans h2 (Nat.mul_le_mul_right _ h1)
  exact Nat.div_le_of_le_mul (by linarith)

theorem nAct_Rof {n : ℕ} (b : Fin n → Fin 2 → ℕ) (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s) :
    nAct (iter b (Rof n s) st) ≤ min (4 * (s + 1)) n := by
  have h1 := nAct_bound b s st hG (Rof n s)
  have h2 := div_Rof n s
  have h3 := nAct_le (iter b (Rof n s) st)
  exact le_min (by omega) h3

theorem clog_le_pred (k : ℕ) (hk : 1 ≤ k) : Nat.clog 2 k ≤ k - 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this; simp
    · apply Nat.clog_le_of_le_pow
      have : k ≤ 2 ^ (k - 1) := by
        have := Nat.lt_two_pow_self (n := k - 1)
        omega
      exact this

theorem s_Rof_le (n s : ℕ) : s * Rof n s ≤ n := by
  unfold Rof
  set k := (n + 2 * s + 1) / (2 * s + 2) with hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]; simp
  · have h1 := clog_le_pred k h0
    have h2 : (k - 1) * (2 * s + 2) ≤ n := by
      have := Nat.div_mul_le_self (n + 2 * s + 1) (2 * s + 2)
      rw [← hk] at this
      have e : (k - 1) * (2 * s + 2) + (2 * s + 2) = k * (2 * s + 2) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    calc s * Nat.clog 2 k ≤ s * (k - 1) := Nat.mul_le_mul_left _ h1
      _ ≤ n := by nlinarith

/-! ### Equivariance -/

section perm

variable {n : ℕ} (b : Fin n → Fin 2 → ℕ) (π : Equiv.Perm (Fin n))

theorem deg_perm (st : Fin n → ℕ) (v : ℕ) :
    deg (fun i t => b (π i) t) (st ∘ π) v = deg b st v := by
  classical
  unfold deg
  apply Finset.card_bij (fun x _ => (π x.1, x.2))
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (π.injective h.1) h.2
  · intro y hy
    refine ⟨(π.symm y.1, y.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have := (Finset.mem_filter.1 hy).2
    simpa using this

theorem step_perm (st : Fin n → ℕ) :
    step (fun i t => b (π i) t) (st ∘ π) = step b st ∘ π := by
  funext i
  simp only [step, Function.comp, deg_perm]

theorem iter_perm (st : Fin n → ℕ) : ∀ R,
    iter (fun i t => b (π i) t) R (st ∘ π) = iter b R st ∘ π
  | 0 => rfl
  | R + 1 => by rw [iter_succ', iter_succ', iter_perm st R, step_perm]

end perm

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.SecXComb2 =====
section

/-! # OblivRAMLib2.SecXComb2 — spreading over the sampler is a uniform arrangement

`realL m St`: sample the chosen slots with `seqSub`, a uniformly random enumeration of `St`,
and put the enumeration in order into the chosen slots. `idealL m St`: `canon St ∘ σ` for a
uniform permutation `σ` of the `m` slots. `realL_eq_idealL`: the two laws agree. -/

set_option autoImplicit false

namespace OblivRAMLib2.SecXComb

/-! ## Spreading a list over chosen slots -/

def spreadL {α : Type*} : List Bool → List α → List (Option α)
  | [], _ => []
  | true :: bs, x :: xs => some x :: spreadL bs xs
  | true :: bs, [] => none :: spreadL bs []
  | false :: bs, xs => none :: spreadL bs xs

variable {α : Type*}

theorem spreadL_length : ∀ (bs : List Bool) (xs : List α), (spreadL bs xs).length = bs.length
  | [], _ => rfl
  | true :: bs, _ :: xs => by simp [spreadL, spreadL_length bs xs]
  | true :: bs, [] => by simp [spreadL, spreadL_length bs []]
  | false :: bs, xs => by simp [spreadL, spreadL_length bs xs]

theorem spreadL_isSome : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).map Option.isSome = bs
  | [], _, _ => rfl
  | true :: bs, _ :: xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_some]
    rw [spreadL_isSome bs xs (by simp [List.count_cons] at h; omega)]
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_none]
    rw [spreadL_isSome bs xs (by simpa [List.count_cons] using h)]

theorem spreadL_filterMap : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).filterMap id = xs
  | [], xs, h => by simp at h; simp [spreadL, h]
  | true :: bs, x :: xs, h => by
    have := spreadL_filterMap bs xs (by simp [List.count_cons] at h; omega)
    simpa [spreadL] using this
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    have := spreadL_filterMap bs xs (by simpa [List.count_cons] using h)
    simpa [spreadL] using this

theorem spreadL_recon : ∀ (L : List (Option α)), spreadL (L.map Option.isSome) (L.filterMap id) = L
  | [] => rfl
  | none :: L => by have := spreadL_recon L; simpa [spreadL] using this
  | some x :: L => by have := spreadL_recon L; simpa [spreadL] using this

theorem spreadL_mem : ∀ (bs : List Bool) (xs : List α) (p : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → y ∈ xs
  | [], _, p, y, h => by simp [spreadL] at h
  | true :: bs, x :: xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h; simp [h]
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact List.mem_cons_of_mem _ (spreadL_mem bs xs p y h)
  | true :: bs, [], p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs [] p y h
  | false :: bs, xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs xs p y h

theorem spreadL_inj : ∀ (bs : List Bool) (xs : List α), xs.Nodup → ∀ (p q : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → (spreadL bs xs).getD q none = some y → p = q
  | [], _, _, p, q, y, h, _ => by simp [spreadL] at h
  | true :: bs, x :: xs, hn, p, q, y, hp, hq => by
    have hn' := List.nodup_cons.mp hn
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hp; exact absurd (spreadL_mem bs xs q x hq) hn'.1
    | succ p =>
      cases q with
      | zero =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hq; exact absurd (spreadL_mem bs xs p x hp) hn'.1
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn'.2 p q y hp hq]
  | true :: bs, [], hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs [] hn p q y hp hq]
  | false :: bs, xs, hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn p q y hp hq]

/-! ## Slot functions -/

def toFunL {m : ℕ} (L : List (Option α)) : Fin m → Option α := fun q => L.getD q none

theorem toFunL_ofFn {m : ℕ} (A : Fin m → Option α) : toFunL (List.ofFn A) = A := by
  funext q; simp [toFunL]

theorem ofFn_toFunL {m : ℕ} (L : List (Option α)) (h : L.length = m) :
    List.ofFn (toFunL (m := m) L) = L := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [toFunL, List.getElem?_eq_getElem h2]

variable {n : ℕ}

/-- `A` is an arrangement of `St`: injective on its filled slots, filled exactly with `St`. -/
def InjP {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) : Prop :=
  (∀ p q i, A p = some i → A q = some i → p = q) ∧ (∀ p i, A p = some i → i ∈ St) ∧
    (∀ i ∈ St, ∃ p, A p = some i)

/-- The `j`-th smallest element of `St`. -/
noncomputable def e0 (St : Finset (Fin n)) (j : Fin St.card) : Fin n := St.orderEmbOfFin rfl j

theorem e0_mem (St : Finset (Fin n)) (j : Fin St.card) : e0 St j ∈ St :=
  St.orderEmbOfFin_mem rfl j

theorem e0_inj (St : Finset (Fin n)) : Function.Injective (e0 St) :=
  (St.orderEmbOfFin rfl).injective

theorem e0_surj (St : Finset (Fin n)) (i : Fin n) (hi : i ∈ St) : ∃ j, e0 St j = i := by
  refine ⟨(St.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  have := St.coe_orderIsoOfFin_apply rfl ((St.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  simp only [OrderIso.apply_symm_apply] at this
  simp only [e0]; rw [← this]

/-- The enumeration of `St` ordered by `γ`. -/
noncomputable def ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : List (Fin n) :=
  List.ofFn fun j => e0 St (γ j)

theorem ell_inj (St : Finset (Fin n)) : Function.Injective (ell St) := by
  intro γ γ' h
  have := List.ofFn_injective h
  ext j
  have := congrFun this j
  exact congrArg Fin.val (e0_inj St this)

theorem ell_nodup (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : (ell St γ).Nodup := by
  unfold ell
  rw [List.nodup_ofFn]
  exact (e0_inj St).comp γ.injective

theorem ell_length (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) :
    (ell St γ).length = St.card := by simp [ell]

theorem mem_ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (x : Fin n) :
    x ∈ ell St γ ↔ x ∈ St := by
  simp only [ell, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩; exact e0_mem St _
  · intro hx
    obtain ⟨j, hj⟩ := e0_surj St x hx
    exact ⟨γ.symm j, by simp [hj]⟩

theorem enum_exists (St : Finset (Fin n)) (l : List (Fin n)) (hnd : l.Nodup)
    (hlen : l.length = St.card) (hmem : ∀ x, x ∈ l ↔ x ∈ St) :
    ∃ γ : Equiv.Perm (Fin St.card), l = ell St γ := by
  classical
  let g : Fin St.card → Fin n := fun j => l.get ⟨j, by omega⟩
  have hg : ∀ j, g j ∈ St := fun j => (hmem _).mp (List.get_mem _ _)
  let k : Fin St.card → Fin St.card := fun j => Classical.choose (e0_surj St (g j) (hg j))
  have hk : ∀ j, e0 St (k j) = g j := fun j => Classical.choose_spec (e0_surj St (g j) (hg j))
  have kinj : Function.Injective k := by
    intro a b h
    have e : g a = g b := by rw [← hk a, ← hk b, h]
    have := (List.Nodup.get_inj_iff hnd).mp e
    exact Fin.ext (by simpa using congrArg Fin.val this)
  refine ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.mp kinj), ?_⟩
  apply List.ext_getElem (by simp [ell, hlen])
  intro i h1 h2
  simp only [ell, List.getElem_ofFn, Equiv.ofBijective_apply]
  rw [hk]; rfl

/-! ## The two laws -/

/-- Real stash law: sampler slots, uniformly ordered enumeration of `St`, spread in order. -/
noncomputable def realL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (seqSub m St.card).bind fun bits =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map fun γ =>
      toFunL (spreadL bits (ell St γ))

/-- Canonical placement: slot `q < |St|` holds the `q`-th smallest element of `St`. -/
noncomputable def canon (m : ℕ) (St : Finset (Fin n)) : Fin m → Option (Fin n) := fun q =>
  if h : q.val < St.card then some (e0 St ⟨q, h⟩) else none

noncomputable def idealL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun σ : Equiv.Perm (Fin m) => canon m St ∘ ⇑σ

theorem injP_spread {m : ℕ} (St : Finset (Fin n)) (bits : List Bool) (hb : VL m St.card bits)
    (γ : Equiv.Perm (Fin St.card)) : InjP St (toFunL (m := m) (spreadL bits (ell St γ))) := by
  have hc : (ell St γ).length = bits.count true := by rw [ell_length, hb.2]
  refine ⟨fun p q i hp hq => Fin.ext (spreadL_inj bits _ (ell_nodup St γ) p q i hp hq),
    fun p i hp => (mem_ell St γ i).mp (spreadL_mem bits _ p i hp), fun i hi => ?_⟩
  have hi' : i ∈ (spreadL bits (ell St γ)).filterMap id := by
    rw [spreadL_filterMap bits _ hc]; exact (mem_ell St γ i).mpr hi
  rw [List.mem_filterMap] at hi'
  obtain ⟨o, ho, hoi⟩ := hi'
  simp only [id] at hoi; subst hoi
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem ho
  have hpm : p < m := by rw [spreadL_length, hb.1] at hp; exact hp
  refine ⟨⟨p, hpm⟩, ?_⟩
  simp only [toFunL]
  rw [List.getD_eq_getElem _ _ hp, hpe]

theorem filterMap_ofFn_eq {m : ℕ} (A : Fin m → Option (Fin n)) :
    (List.ofFn A).filterMap id = (List.finRange m).filterMap A := by
  rw [List.ofFn_eq_map, List.filterMap_map]; rfl

theorem injP_list {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    ((List.ofFn A).filterMap id).Nodup ∧ ((List.ofFn A).filterMap id).length = St.card ∧
      ∀ x, x ∈ (List.ofFn A).filterMap id ↔ x ∈ St := by
  classical
  rw [filterMap_ofFn_eq]
  have hnd : ((List.finRange m).filterMap A).Nodup :=
    (List.nodup_finRange m).filterMap (fun a a' b ha ha' => hA.1 a a' b ha ha')
  have hmem : ∀ x, x ∈ (List.finRange m).filterMap A ↔ x ∈ St := by
    intro x
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨p, hp⟩ => hA.2.1 p x hp, fun hx => hA.2.2 x hx⟩
  refine ⟨hnd, ?_, hmem⟩
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp [hmem x]

theorem count_isSome {m : ℕ} (A : Fin m → Option (Fin n)) :
    ((List.ofFn A).map Option.isSome).count true = ((List.ofFn A).filterMap id).length := by
  induction (List.ofFn A) with
  | nil => rfl
  | cons o L ih =>
    cases o with
    | none => simp [ih]
    | some x => simp [List.count_cons, ih]

open Classical in
theorem realL_apply {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) (A : Fin m → Option (Fin n)) :
    realL m St A = if InjP St A then ((m.choose St.card : ENNReal))⁻¹ *
      ((St.card.factorial : ENNReal))⁻¹ else 0 := by
  classical
  unfold realL
  rw [PMF.bind_apply]
  split_ifs with hA
  · set L := List.ofFn A
    set bA := L.map Option.isSome
    obtain ⟨hnd, hlen, hmem⟩ := injP_list St A hA
    have hvA : VL m St.card bA := ⟨by simp [bA, L], by rw [count_isSome, hlen]⟩
    have hF : ∀ (bits : List Bool), VL m St.card bits → Function.Injective
        (fun γ : Equiv.Perm (Fin St.card) => toFunL (m := m) (spreadL bits (ell St γ))) := by
      intro bits hb γ γ' h
      have h1 := congrArg List.ofFn h
      simp only at h1
      rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1]),
        ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
      have h2 := congrArg (List.filterMap id) h1
      rw [spreadL_filterMap _ _ (by rw [ell_length, hb.2]),
        spreadL_filterMap _ _ (by rw [ell_length, hb.2])] at h2
      exact ell_inj St h2
    rw [tsum_eq_single bA]
    · rw [seqSub_apply m _ hm, if_pos hvA]
      congr 1
      obtain ⟨γ0, hγ0⟩ := enum_exists St _ hnd hlen hmem
      have e : toFunL (m := m) (spreadL bA (ell St γ0)) = A := by
        rw [← hγ0, spreadL_recon, toFunL_ofFn]
      rw [← e, uniform_map_inj_apply _ (hF bA hvA), Fintype.card_perm, Fintype.card_fin]
    · intro bits hne
      by_cases hb : VL m St.card bits
      · rw [map_apply_not_range _ _ _ ?_, mul_zero]
        intro γ he
        apply hne
        have h1 := congrArg List.ofFn he
        rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
        show bits = (List.ofFn A).map Option.isSome
        rw [← h1, spreadL_isSome _ _ (by rw [ell_length, hb.2])]
      · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]
  · refine ENNReal.tsum_eq_zero.mpr fun bits => ?_
    by_cases hb : VL m St.card bits
    · rw [map_apply_not_range _ _ _ ?_, mul_zero]
      intro γ he
      exact hA (he ▸ injP_spread St bits hb γ)
    · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]

theorem injP_canon {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) : InjP St (canon m St) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold canon at hp hq
    split_ifs at hp hq with h1 h2
    simp only [Option.some.injEq] at hp hq
    have := e0_inj St (hp.trans hq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · unfold canon at hp; split_ifs at hp with h1
    simp only [Option.some.injEq] at hp; rw [← hp]; exact e0_mem St _
  · obtain ⟨j, hj⟩ := e0_surj St i hi
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [canon, j.2, dif_pos]; rw [← hj]

theorem injP_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (σ : Equiv.Perm (Fin m)) : InjP St (A ∘ σ) := by
  refine ⟨fun p q i hp hq => σ.injective (hA.1 _ _ i hp hq), fun p i hp => hA.2.1 _ i hp,
    fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := hA.2.2 i hi
  exact ⟨σ.symm p, by simp [hp]⟩

theorem card_some {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    Fintype.card {q // A q ≠ none} = St.card := by
  classical
  have hs : ∀ q : {q // A q ≠ none}, ∃ i, A q = some i := fun q => Option.ne_none_iff_exists'.mp q.2
  let f : {q // A q ≠ none} → St := fun q => ⟨Classical.choose (hs q),
    hA.2.1 q _ (Classical.choose_spec (hs q))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : Classical.choose (hs a) = Classical.choose (hs b) := congrArg Subtype.val h
      apply Subtype.ext
      apply hA.1 a b (Classical.choose (hs a)) (Classical.choose_spec (hs a))
      rw [h']; exact Classical.choose_spec (hs b)
    · intro ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hA.2.2 i hi
      have hpn : A p ≠ none := by simp [hp]
      refine ⟨⟨p, hpn⟩, Subtype.ext ?_⟩
      have e : some i = some (Classical.choose (hs ⟨p, hpn⟩)) :=
        hp.symm.trans (Classical.choose_spec (hs ⟨p, hpn⟩))
      exact (Option.some.inj e).symm
  rw [Fintype.card_of_bijective hf]; simp

theorem trans_inj {m : ℕ} (St : Finset (Fin n)) (A A' : Fin m → Option (Fin n))
    (hA : InjP St A) (hA' : InjP St A') : ∃ τ : Equiv.Perm (Fin m), ∀ q, A (τ q) = A' q := by
  classical
  have hs : ∀ q : {q // A' q ≠ none}, ∃ i, A' q = some i := fun q =>
    Option.ne_none_iff_exists'.mp q.2
  have hp : ∀ q : {q // A' q ≠ none}, ∃ p, A p = A' q := by
    intro q
    obtain ⟨i, hi⟩ := hs q
    obtain ⟨p, hp⟩ := hA.2.2 i (hA'.2.1 q i hi)
    exact ⟨p, hp.trans hi.symm⟩
  let φ : {q // A' q ≠ none} → {p // A p ≠ none} := fun q =>
    ⟨Classical.choose (hp q), by rw [Classical.choose_spec (hp q)]; exact q.2⟩
  have hφ : ∀ q, A (φ q) = A' q := fun q => Classical.choose_spec (hp q)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b h
      have e : A' a = A' b := by rw [← hφ a, ← hφ b, h]
      obtain ⟨i, hi⟩ := hs a
      exact Subtype.ext (hA'.1 a b i hi (e ▸ hi))
    · intro ⟨p, hpn⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hpn
      obtain ⟨q, hq⟩ := hA'.2.2 i (hA.2.1 p i hi)
      refine ⟨⟨q, by simp [hq]⟩, Subtype.ext ?_⟩
      exact hA.1 _ _ i ((hφ ⟨q, _⟩).trans hq) hi
  have hc : Fintype.card {q // ¬ (A' q ≠ none)} = Fintype.card {p // ¬ (A p ≠ none)} := by
    have c1 := Fintype.card_subtype_compl (fun q => A' q ≠ none)
    have c2 := Fintype.card_subtype_compl (fun q => A q ≠ none)
    rw [card_some St A hA] at c2; rw [card_some St A' hA'] at c1
    rw [c1, c2]
  let e2 := Fintype.equivOfCardEq hc
  let τf : Fin m → Fin m := fun q =>
    if h : A' q ≠ none then (φ ⟨q, h⟩).1 else (e2 ⟨q, h⟩).1
  have hτ : ∀ q, A (τf q) = A' q := by
    intro q
    by_cases h : A' q ≠ none
    · simp only [τf, dif_pos h]; exact hφ ⟨q, h⟩
    · simp only [τf, dif_neg h]
      have := (e2 ⟨q, h⟩).2
      push Not at h this
      rw [h, this]
  have inj : Function.Injective τf := by
    intro a b hab
    by_cases ha : A' a ≠ none
    · by_cases hb : A' b ≠ none
      · simp only [τf, dif_pos ha, dif_pos hb] at hab
        exact congrArg Subtype.val (bij.1 (Subtype.ext hab))
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at hb; rw [e1, hb] at e2; exact ha e2
    · by_cases hb : A' b ≠ none
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at ha; rw [e1, ha] at e2; exact hb e2.symm
      · simp only [τf, dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val ((e2.injective) (Subtype.ext hab))
  exact ⟨Equiv.ofBijective τf (Finite.injective_iff_bijective.mp inj), hτ⟩

theorem idealL_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n))
    (τ : Equiv.Perm (Fin m)) : idealL m St (A ∘ τ) = idealL m St A := by
  have e : idealL m St = (idealL m St).map (fun B => B ∘ τ) := by
    unfold idealL
    rw [PMF.map_comp]
    have := OblivRAMLib.uniform_map_equiv (Equiv.mulRight τ)
    conv_lhs => rw [← this]
    rw [PMF.map_comp]
    rfl
  rw [e, map_apply_inj _ (fun B : Fin m → Option (Fin n) => B ∘ τ) ?_ A]
  · rw [← e]
  · intro B B' h
    funext q
    have := congrFun h (τ.symm q)
    simpa using this

theorem realL_eq_idealL {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) :
    realL m St = idealL m St := by
  classical
  apply pmf_eq_of_const (InjP St)
  · intro a b ha hb; rw [realL_apply St hm, realL_apply St hm, if_pos ha, if_pos hb]
  · intro a ha; rw [realL_apply St hm, if_neg ha]
  · intro a b ha hb
    obtain ⟨τ, hτ⟩ := trans_inj St a b ha hb
    have : b = a ∘ τ := funext fun q => (hτ q).symm
    rw [this, idealL_comp]
  · intro a ha
    unfold idealL
    exact map_apply_not_range _ _ _ (fun σ he => ha (by rw [← he]; exact injP_comp St _ (injP_canon St hm) σ))

end OblivRAMLib2.SecXComb

end


-- ===== Solutions.OblivRAMLib2.SecXComb3 =====
section

/-! # OblivRAMLib2.SecXComb3 — the stash order taken from the secret input order

`lidx π St`: the elements of `St` listed by their position in the shuffled input (position `p`
holds input index `π p`). Averaging over the permutations of `St` (`α_γ`, which leave the rest of
the input in place) shows that this enumeration is uniform and independent of everything that is
invariant under such permutations (`lidx_law`). Combined with `realL_eq_idealL`, the real stash
(sampler + spread of `lidx`) and the real table order are jointly distributed as the ideal
`canon St ∘ σ₁` and a fresh uniform `σ` (`stash_table_law`). -/

set_option autoImplicit false

namespace OblivRAMLib2.SecXComb

variable {n : ℕ}

/-- Elements of `St` in the order of their positions in the shuffled input. -/
def lidx (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter fun p => decide (π p ∈ St)).map π

theorem lidx_nodup (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) : (lidx π St).Nodup :=
  ((List.nodup_finRange n).filter _).map π.injective

theorem mem_lidx (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) (x : Fin n) :
    x ∈ lidx π St ↔ x ∈ St := by
  simp only [lidx, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hx; exact ⟨π.symm x, by simpa using hx, by simp⟩

theorem lidx_length (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) :
    (lidx π St).length = St.card := by
  classical
  rw [← List.toFinset_card_of_nodup (lidx_nodup π St)]
  congr 1; ext x; simp [mem_lidx]

theorem lidx_enum (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) :
    ∃ δ : Equiv.Perm (Fin St.card), lidx π St = ell St δ :=
  enum_exists St _ (lidx_nodup π St) (lidx_length π St) (mem_lidx π St)

/-- The relabelling of `St` by `γ` (identity off `St`). -/
noncomputable def relab (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : Equiv.Perm (Fin n) :=
  γ.extendDomain (St.orderIsoOfFin rfl).toEquiv

theorem relab_e0 (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (j : Fin St.card) :
    relab St γ (e0 St j) = e0 St (γ j) := by
  have h := Equiv.Perm.extendDomain_apply_image γ (St.orderIsoOfFin rfl).toEquiv j
  have c : ∀ k, (((St.orderIsoOfFin rfl).toEquiv k : {x // x ∈ St}) : Fin n) = e0 St k :=
    fun k => St.coe_orderIsoOfFin_apply rfl k
  rw [← c, ← c]; exact h

theorem relab_out (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (i : Fin n) (hi : i ∉ St) :
    relab St γ i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype γ _ hi

theorem relab_mem (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (i : Fin n) :
    relab St γ i ∈ St ↔ i ∈ St := by
  by_cases hi : i ∈ St
  · obtain ⟨j, rfl⟩ := e0_surj St i hi
    rw [relab_e0]; exact ⟨fun _ => e0_mem St j, fun _ => e0_mem St _⟩
  · rw [relab_out St γ i hi]

theorem lidx_relab (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) :
    lidx (relab St γ * π) St = (lidx π St).map (relab St γ) := by
  simp only [lidx, List.map_map]
  congr 1
  apply List.filter_congr; intro p _; simp [Equiv.Perm.mul_apply, relab_mem]

theorem ell_relab (St : Finset (Fin n)) (γ δ : Equiv.Perm (Fin St.card)) :
    (ell St δ).map (relab St γ) = ell St (γ * δ) := by
  simp only [ell, List.map_ofFn]
  congr 1; funext j; simp [relab_e0]

theorem bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    p.bind (fun a => q.map (f a)) = q.bind (fun b => p.map (fun a => f a b)) := by
  simp only [← PMF.bind_pure_comp]; rw [PMF.bind_comm]; rfl

/-- **The position order of `St` is a uniform enumeration, independent of `Y ∘ π`.** -/
theorem lidx_law {β : Type*} (St : Finset (Fin n)) (Y : Fin n → β)
    (hY : ∀ i ∈ St, ∀ i' ∈ St, Y i = Y i') :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π : Equiv.Perm (Fin n) => (lidx π St, Y ∘ ⇑π)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).bind fun γ =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun π : Equiv.Perm (Fin n) => (ell St γ, Y ∘ ⇑π)) := by
  set G : Equiv.Perm (Fin n) → List (Fin n) × (Fin n → β) := fun π => (lidx π St, Y ∘ ⇑π)
  have hYr : ∀ γ π, Y ∘ ⇑(relab St γ * π) = Y ∘ ⇑π := by
    intro γ π; funext p
    simp only [Function.comp, Equiv.Perm.mul_apply]
    by_cases h : π p ∈ St
    · exact hY _ ((relab_mem St γ _).mpr h) _ h
    · rw [relab_out St γ _ h]
  have inv : ∀ γ, (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map G =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π => G (relab St γ * π)) := by
    intro γ
    conv_lhs => rw [← OblivRAMLib.uniform_map_equiv (Equiv.mulLeft (relab St γ))]
    rw [PMF.map_comp]
    rfl
  calc (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map G
      = (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).bind fun γ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π => G (relab St γ * π)) := by
        rw [OblivRAMLib.bind_const_eq _ _ ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map G)
          (fun γ => (inv γ).symm)]
    _ = (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).bind fun γ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
            (fun π => ((lidx π St).map (relab St γ), Y ∘ ⇑π)) := by
        congr 1; funext γ; congr 1; funext π
        simp only [G, lidx_relab, hYr]
    _ = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map
            (fun γ => ((lidx π St).map (relab St γ), Y ∘ ⇑π)) := bind_map_comm _ _ _
    _ = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map
            (fun γ => (ell St γ, Y ∘ ⇑π)) := by
        congr 1; funext π
        obtain ⟨δ, hδ⟩ := lidx_enum π St
        simp only [hδ, ell_relab]
        conv_rhs => rw [← OblivRAMLib.uniform_map_equiv (Equiv.mulRight δ)]
        rw [PMF.map_comp]
        rfl
    _ = _ := (bind_map_comm _ _ _).symm

/-- **Stash and table order.** The real stash (sequential sampler, then the elements of `St`
spread in position order) together with any `St`-symmetric view of the input order has the law
of `canon St ∘ σ₁` and `Y ∘ σ` for independent uniform `σ₁`, `σ`. -/
theorem stash_table_law {β γ : Type*} (m : ℕ) (St : Finset (Fin n)) (hm : St.card ≤ m)
    (Y : Fin n → β) (hY : ∀ i ∈ St, ∀ i' ∈ St, Y i = Y i')
    (F : (Fin m → Option (Fin n)) → (Fin n → β) → γ) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π : Equiv.Perm (Fin n) =>
      (seqSub m St.card).map (fun bits => F (toFunL (spreadL bits (lidx π St))) (Y ∘ ⇑π))) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind (fun σ₁ : Equiv.Perm (Fin m) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun σ : Equiv.Perm (Fin n) => F (canon m St ∘ ⇑σ₁) (Y ∘ ⇑σ))) := by
  have h1 : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π : Equiv.Perm (Fin n) =>
      (seqSub m St.card).map (fun bits => F (toFunL (spreadL bits (lidx π St))) (Y ∘ ⇑π))) =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun π : Equiv.Perm (Fin n) => (lidx π St, Y ∘ ⇑π))).bind
        (fun p => (seqSub m St.card).map (fun bits => F (toFunL (spreadL bits p.1)) p.2)) := by
    rw [PMF.bind_map]; rfl
  rw [h1, lidx_law St Y hY, PMF.bind_bind]
  simp only [PMF.bind_map]
  -- now: E_γ E_π E_bits F (spread bits (ell γ)) (Yπ)
  have h2 : ∀ γ : Equiv.Perm (Fin St.card),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (((fun p : List (Fin n) × (Fin n → β) =>
        (seqSub m St.card).map (fun bits => F (toFunL (spreadL bits p.1)) p.2))) ∘
          (fun π : Equiv.Perm (Fin n) => (ell St γ, Y ∘ ⇑π))) =
      (seqSub m St.card).bind (fun bits => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun π : Equiv.Perm (Fin n) => F (toFunL (spreadL bits (ell St γ))) (Y ∘ ⇑π))) := by
    intro γ; exact bind_map_comm _ _ _
  simp only [h2]
  rw [PMF.bind_comm]
  have h3 : ∀ bits : List Bool, (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).bind
      (fun γ => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun π : Equiv.Perm (Fin n) => F (toFunL (spreadL bits (ell St γ))) (Y ∘ ⇑π))) =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map
        (fun γ => toFunL (m := m) (spreadL bits (ell St γ)))).bind
        (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun π : Equiv.Perm (Fin n) => F A (Y ∘ ⇑π))) := by
    intro bits; rw [PMF.bind_map]; rfl
  simp only [h3]
  rw [← PMF.bind_bind]
  have h4 : (seqSub m St.card).bind (fun bits =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map
        (fun γ => toFunL (m := m) (spreadL bits (ell St γ)))) = realL m St := rfl
  rw [h4, realL_eq_idealL St hm, idealL, PMF.bind_map]
  rfl

end OblivRAMLib2.SecXComb

end


-- ===== Solutions.OblivRAMLib2.SecXCond =====
section

/-! # OblivRAMLib2.SecXCond — the lookup history as a conditioning event

For the adaptive process `realP q nx O` whose step appends `(A h, LT x)`:
* `realP_factor`: `Pr[realP O T h = h0] = c · 1[cond O h h0]`, where `c` does not depend on `O`
  and `cond O h h0` says that every queried point `d` of the steps after `h` has
  `LT (O d) =` the recorded trace;
* `disint`: for a random `ω` with `O = H ω`, the joint law of the history and any `g ω` is the
  law of the history followed by the conditional law of `g` given `cond`. -/

set_option autoImplicit false

namespace OblivRAMLib2.SecXCond

open OblivRAMLib

variable {D X Ans Tr : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]

/-- Every query made at a step after `h` (along `h0`) is answered consistently with the trace. -/
def cond (q : List (Ans × Tr) → Option D) (LT : X → Tr) (O : D → X) (h h0 : List (Ans × Tr)) :
    Prop :=
  ∀ i d, h.length ≤ i → q (h0.take i) = some d → ∀ e ∈ h0[i]?, LT (O d) = e.2

variable (q : List (Ans × Tr) → Option D) (A : List (Ans × Tr) → Ans) (LT : X → Tr)

/-- The step function of a lookup process. -/
def nxA (h : List (Ans × Tr)) (x : X) : List (Ans × Tr) := h ++ [(A h, LT x)]

theorem realP_prefix (O : D → X) : ∀ T (h h0 : List (Ans × Tr)),
    realP q (nxA A LT) O T h h0 ≠ 0 → h0.take h.length = h ∧ h0.length = h.length + T := by
  intro T
  induction T with
  | zero =>
    intro h h0 hne
    simp only [realP, PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    obtain ⟨rfl, -⟩ := hne
    simp
  | succ T ih =>
    intro h h0 hne
    simp only [realP] at hne
    have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
        h0.take h.length = h ∧ h0.length = h.length + (T + 1) := by
      intro x hx
      obtain ⟨h1, h2⟩ := ih _ _ hx
      simp only [nxA, List.length_append, List.length_singleton] at h1 h2
      refine ⟨?_, by omega⟩
      have := congrArg (List.take h.length) h1
      rw [List.take_take, min_eq_left (by omega), List.take_left' rfl] at this
      exact this
    cases hq : q h with
    | some d => rw [hq] at hne; exact key _ hne
    | none =>
      rw [hq] at hne
      simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
        not_or] at hne
      obtain ⟨x, -, hx⟩ := hne
      exact key x hx

theorem cond_step (O : D → X) (h h0 : List (Ans × Tr)) (x : X)
    (hpre : h0.take (h.length + 1) = nxA A LT h x) :
    cond q LT O h h0 ↔ ((∀ d, q h = some d → LT (O d) = LT x) ∧
      cond q LT O (nxA A LT h x) h0) := by
  have hlen1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
  have hh : h0.take h.length = h := by
    have := congrArg (List.take h.length) hpre
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [this]; simp [nxA]
  have he : h0[h.length]? = some (A h, LT x) := by
    have h1 : (h0.take (h.length + 1))[h.length]? = some (A h, LT x) := by
      rw [hpre]; simp [nxA]
    rw [List.getElem?_take] at h1
    simpa using h1
  constructor
  · intro hc
    refine ⟨fun d hd => ?_, fun i d hi hqi e he' => hc i d (by rw [hlen1] at hi; omega) hqi e he'⟩
    have := hc h.length d le_rfl (by rw [hh]; exact hd) (A h, LT x) (by rw [he]; rfl)
    exact this
  · rintro ⟨h1, h2⟩ i d hi hqi e he'
    by_cases hie : i = h.length
    · subst hie
      rw [he] at he'
      simp only [Option.mem_def, Option.some.injEq] at he'
      subst he'
      rw [hh] at hqi
      exact h1 d hqi
    · exact h2 i d (by rw [hlen1]; omega) hqi e he'

open Classical in
theorem realP_factor : ∀ T (h h0 : List (Ans × Tr)), ∃ c : ENNReal, ∀ O : D → X,
    realP q (nxA A LT) O T h h0 = if cond q LT O h h0 then c else 0 := by
  intro T
  induction T with
  | zero =>
    intro h h0
    refine ⟨if h0 = h then 1 else 0, fun O => ?_⟩
    simp only [realP, PMF.pure_apply]
    by_cases e : h0 = h
    · subst e
      have : cond q LT O h0 h0 := by
        intro i d hi _ e he
        rw [List.getElem?_eq_none (by omega)] at he; simp at he
      simp [this]
    · simp [e]
  | succ T ih =>
    intro h h0
    by_cases hx : ∃ x, h0.take (h.length + 1) = nxA A LT h x
    · obtain ⟨x0, hx0⟩ := hx
      obtain ⟨c1, hc1⟩ := ih (nxA A LT h x0) h0
      have hval : ∀ (O : D → X) (x : X), realP q (nxA A LT) O T (nxA A LT h x) h0 =
          if nxA A LT h x = nxA A LT h x0 then (if cond q LT O (nxA A LT h x0) h0 then c1 else 0)
          else 0 := by
        intro O x
        split_ifs with e1 e2
        · rw [e1, hc1, if_pos e2]
        · rw [e1, hc1, if_neg e2]
        · by_contra hne
          obtain ⟨p1, -⟩ := realP_prefix q A LT O T _ _ hne
          apply e1
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rw [l1] at p1; rw [← p1, hx0]
      cases hq : q h with
      | some d =>
        refine ⟨c1, fun O => ?_⟩
        simp only [realP, hq]
        rw [hval O (O d), cond_step q A LT O h h0 x0 hx0]
        by_cases e : nxA A LT h (O d) = nxA A LT h x0
        · have eLT : LT (O d) = LT x0 := by
            simpa [nxA] using e
          rw [if_pos e]
          have h' : ∀ d', q h = some d' → LT (O d') = LT x0 := by
            intro d' hd'; rw [hq] at hd'; cases hd'; exact eLT
          by_cases hc : cond q LT O (nxA A LT h x0) h0
          · rw [if_pos hc, if_pos ⟨h', hc⟩]
          · rw [if_neg hc, if_neg (fun x => hc x.2)]
        · have : ¬ LT (O d) = LT x0 := fun h' => e (by simp [nxA, h'])
          rw [if_neg e, if_neg (fun hc => this (hc.1 d hq))]
      | none =>
        refine ⟨∑' x, (PMF.uniformOfFintype X) x *
          (if nxA A LT h x = nxA A LT h x0 then c1 else 0), fun O => ?_⟩
        simp only [realP, hq, PMF.bind_apply]
        rw [cond_step q A LT O h h0 x0 hx0]
        simp only [hq, reduceCtorEq, false_imp_iff, implies_true, true_and]
        simp only [hval O]
        by_cases hc : cond q LT O (nxA A LT h x0) h0
        · simp only [hc, if_true]
        · simp [hc]
    · refine ⟨0, fun O => ?_⟩
      have z : realP q (nxA A LT) O (T + 1) h h0 = 0 := by
        by_contra hne
        obtain ⟨p1, p2⟩ := realP_prefix q A LT O (T + 1) h h0 hne
        apply hx
        have hlt : h.length < h0.length := by omega
        refine ⟨Classical.choice ⟨Classical.arbitrary X⟩, ?_⟩
        -- derive the next entry from the process
        simp only [realP] at hne
        have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
            h0.take (h.length + 1) = nxA A LT h x := by
          intro x hx'
          obtain ⟨q1, -⟩ := realP_prefix q A LT O T _ _ hx'
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rwa [l1] at q1
        exfalso
        cases hq : q h with
        | some d => rw [hq] at hne; exact hx ⟨_, key _ hne⟩
        | none =>
          rw [hq] at hne
          simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
            not_or] at hne
          obtain ⟨x, -, hx'⟩ := hne
          exact hx ⟨x, key x hx'⟩
      rw [z]; simp

/-! ## Disintegration -/

variable {Ω F : Type*} [Fintype Ω] [Nonempty Ω]

open Classical in
/-- Conditional law of `g ω` given that the history `h0` (from the start) is consistent. -/
noncomputable def kappa (H : Ω → D → X) (g : Ω → F) (f0 : F) (h0 : List (Ans × Tr)) : PMF F :=
  if hE : (Finset.univ.filter fun ω => cond q LT (H ω) [] h0).Nonempty then
    (PMF.uniformOfFinset _ hE).map g
  else PMF.pure f0

open Classical in
theorem disint (H : Ω → D → X) (g : Ω → F) (f0 : F) (T : ℕ) :
    (PMF.uniformOfFintype Ω).bind (fun ω => (realP q (nxA A LT) (H ω) T []).map (fun h => (h, g ω))) =
      ((PMF.uniformOfFintype Ω).bind (fun ω => realP q (nxA A LT) (H ω) T [])).bind
        (fun h => (kappa q LT H g f0 h).map (fun f => (h, f))) := by
  ext ⟨h0, y⟩
  obtain ⟨c, hc⟩ := realP_factor q A LT T [] h0
  set E := Finset.univ.filter fun ω => cond q LT (H ω) [] h0 with hE
  have pair : ∀ (p : PMF (List (Ans × Tr))) (z : F),
      (p.map (fun h => (h, z))) (h0, y) = if z = y then p h0 else 0 := by
    intro p z
    split_ifs with e
    · subst e; exact OblivRAMLib2.SecXComb.map_apply_inj p _ (fun a b h => (Prod.mk.inj h).1) h0
    · rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun h => ?_
      simp only [Prod.mk.injEq]
      split_ifs with hh
      · exact absurd hh.2.symm e
      · rfl
  have pair2 : ∀ (p : PMF F) (h : List (Ans × Tr)),
      (p.map (fun f => (h, f))) (h0, y) = if h = h0 then p y else 0 := by
    intro p h
    split_ifs with e
    · subst e; exact OblivRAMLib2.SecXComb.map_apply_inj p _ (fun a b h => (Prod.mk.inj h).2) y
    · rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun f => ?_
      simp only [Prod.mk.injEq]
      split_ifs with hh
      · exact absurd hh.1.symm e
      · rfl
  rw [PMF.bind_apply, PMF.bind_apply]
  simp only [pair, pair2]
  rw [tsum_eq_single h0 (fun h hne => by rw [if_neg hne, mul_zero])]
  rw [if_pos rfl, PMF.bind_apply]
  simp only [hc, PMF.uniformOfFintype_apply, tsum_fintype]
  -- LHS: ∑ ω, u * (if g ω = y then (if cond then c else 0) else 0)
  by_cases hne : E.Nonempty
  · have hk : kappa q LT H g f0 h0 = (PMF.uniformOfFinset E hne).map g := by
      unfold kappa; rw [dif_pos hne]
    rw [hk, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFinset_apply]
    have l1 : ∑ ω : Ω, (Fintype.card Ω : ENNReal)⁻¹ *
        (if g ω = y then (if cond q LT (H ω) [] h0 then c else 0) else 0) =
        (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal) := by
      rw [← Finset.mul_sum]
      rw [mul_assoc]; congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_filter, hE, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : g ω = y <;> by_cases h2 : cond q LT (H ω) [] h0 <;> simp [h1, h2]
    have l2 : ∑ ω : Ω, (Fintype.card Ω : ENNReal)⁻¹ * (if cond q LT (H ω) [] h0 then c else 0) =
        (Fintype.card Ω : ENNReal)⁻¹ * c * (E.card : ENNReal) := by
      rw [← Finset.mul_sum, mul_assoc]; congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, hE, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h2 : cond q LT (H ω) [] h0 <;> simp [h2]
    have l3 : ∑ ω : Ω, (if y = g ω then (if ω ∈ E then (E.card : ENNReal)⁻¹ else 0) else 0) =
        ((E.filter fun ω => g ω = y).card : ENNReal) * (E.card : ENNReal)⁻¹ := by
      have e3 : ∀ ω, (if y = g ω then (if ω ∈ E then (E.card : ENNReal)⁻¹ else 0) else 0) =
          if ω ∈ E.filter (fun ω => g ω = y) then (E.card : ENNReal)⁻¹ else 0 := by
        intro ω
        by_cases h1 : g ω = y
        · simp [h1, Finset.mem_filter]
        · simp [h1, Ne.symm h1, Finset.mem_filter]
      rw [Finset.sum_congr rfl (fun ω _ => e3 ω), Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    rw [l1, l2, l3]
    have hEc : (E.card : ENNReal) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hEt : (E.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal)
        = (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal) *
          ((E.card : ENNReal) * (E.card : ENNReal)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hEc hEt, mul_one]
      _ = _ := by ring
  · have hE0 : ∀ ω, ¬ cond q LT (H ω) [] h0 := by
      intro ω hω; exact hne ⟨ω, by simp [hE, hω]⟩
    simp [hE0]

end OblivRAMLib2.SecXCond


end


-- ===== Solutions.OblivRAMLib2.SecXA =====
section

/-! # OblivRAMLib2.SecXA — functional spec of a table with an exported stash; lookups hybrid

`SpecX`: as `TwoChoice.Spec`, but Build (on the good event) exports the elements of a set
`St O I` of input indices into the stash cells `[3n, 3n + 3m₁)`, arranged by the sequential
sampler in the order of their input positions (`stashLaw`), and the table then holds the
remaining elements (`dropS`). Lookups accept any command `(1, k, c)` with `c ≠ 0`.
`lookupsX_eq`: on a good oracle, the lookup phase and Extract equal the lazy process `realP`
with the functionality's answers. -/

set_option autoImplicit false

namespace OblivRAMLib2.SecX

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)

variable {w n K : ℕ}

/-- The input with the stashed indices removed. -/
def dropS (St : Finset (Fin n)) (I : Fin n → Elem w) : Fin n → Elem w :=
  fun i => if i ∈ St then none else I i

/-- Law of the exported stash for input order `π`. -/
noncomputable def stashLaw (m₁ : ℕ) (I : Fin n → Elem w) (St : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) : PMF (Fin m₁ → Elem w) :=
  (seqSub m₁ St.card).map fun bits => placeArr I (toFunL (spreadL bits (lidx π St)))

structure SpecX (M : Machine w K) (fuel j m₁ : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  stash : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → Good O I →
    (St O I).card ≤ m₁ ∧ ∀ i ∈ St O I, I i ≠ none
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ μ : PMF (Regs w K × Mem w),
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
        μ.map (fun x => some (x.1, x.2, tb)) ∧
      (∀ x ∈ μ.support, Rep O (dropS (St O I) I ∘ π) x.1 x.2) ∧
      μ.map (fun x => readArrAt (3 * n) m₁ x.2) = stashLaw m₁ I (St O I) π
  lookup : ∀ (O : Oracle w) X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X

/-! ## Answers with a stash -/

theorem dropS_distinct (St : Finset (Fin n)) (I : Fin n → Elem w) (hI : DistinctKeys I) :
    DistinctKeys (dropS St I) := by
  intro i j k v v' hi hj
  unfold dropS at hi hj
  split_ifs at hi hj
  exact hI i j k v v' hi hj

/-- The stash arrays the build can export: an arrangement of `St`. -/
def StashOK {m₁ : ℕ} (I : Fin n → Elem w) (St : Finset (Fin n)) (S₁ : Fin m₁ → Elem w) : Prop :=
  ∃ A : Fin m₁ → Option (Fin n), InjP St A ∧ S₁ = placeArr I A

theorem stashLaw_support {m₁ : ℕ} (I : Fin n → Elem w) (St : Finset (Fin n))
    (hcard : St.card ≤ m₁)
    (π : Equiv.Perm (Fin n)) (S₁ : Fin m₁ → Elem w) (hS : S₁ ∈ (stashLaw m₁ I St π).support) :
    StashOK I St S₁ := by
  classical
  unfold stashLaw at hS
  rw [PMF.support_map] at hS
  obtain ⟨bits, hb, rfl⟩ := hS
  have hv : VL m₁ St.card bits := by
    by_contra hv
    have := seqSub_apply m₁ St.card hcard bits
    rw [if_neg hv] at this
    exact (PMF.mem_support_iff _ _).mp hb this
  obtain ⟨δ, hδ⟩ := lidx_enum π St
  exact ⟨_, by rw [hδ]; exact injP_spread St bits hv δ, rfl⟩

theorem comb_some1 {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (k v : Word w)
    (x : Option (Word w)) (h : findKey S₁ k = some v) : combAnswer S₁ S₂ (some k) x = some v := by
  simp [combAnswer, h]

theorem comb_none12 {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (k : Word w)
    (x : Option (Word w)) (h1 : findKey S₁ k = none) (h2 : findKey S₂ k = none) :
    combAnswer S₁ S₂ (some k) x = x := by
  simp [combAnswer, h1, h2]

theorem findKey_none {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ¬ ∃ i v, S i = some (k, v)) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg h]

theorem findKey_some {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∃ i v, S i = some (k, v)) :
    ∃ i, S i = some (k, (findKey S k).getD k) ∧ (findKey S k).isSome := by
  unfold findKey; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩

theorem idealAnswer_some (I : Fin n → Elem w) (k : Word w) (h : ∃ i v, I i = some (k, v)) :
    ∃ i, I i = some (k, (idealAnswer I (some k)).getD k) ∧ (idealAnswer I (some k)).isSome := by
  simp only [idealAnswer]; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩

theorem idealAnswer_none (I : Fin n → Elem w) (k : Word w) (h : ¬ ∃ i v, I i = some (k, v)) :
    idealAnswer I (some k) = none := by
  simp only [idealAnswer]; rw [dif_neg h]

theorem comb_ok {m₁ : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I) (St : Finset (Fin n))
    (S₁ : Fin m₁ → Elem w) (hS : StashOK I St S₁) (S₂ : Fin 0 → Elem w) (k : Word w) :
    combAnswer S₁ S₂ (some k) (idealAnswer (dropS St I) (some k)) = idealAnswer I (some k) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hS
  have h2 : findKey S₂ k = none := findKey_none S₂ k (fun ⟨i, _⟩ => i.elim0)
  have opt_eq : ∀ (o o' : Option (Word w)), o.isSome → o'.isSome → o.getD k = o'.getD k →
      o = o' := by
    intro o o' h1 h2 h3
    cases o <;> cases o' <;> simp_all
  by_cases h1 : ∃ q v, placeArr I A q = some (k, v)
  · obtain ⟨q, hq, hs⟩ := findKey_some _ k h1
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hs
    rw [comb_some1 _ _ k v1 _ hv1]
    -- the stashed element is an input element
    have hq' : placeArr I A q = some (k, v1) := by rw [hq, hv1]; rfl
    unfold placeArr at hq'
    cases hAq : A q with
    | none => rw [hAq] at hq'; simp at hq'
    | some i =>
      rw [hAq] at hq'
      simp only at hq'
      have hex : ∃ i v, I i = some (k, v) := ⟨i, v1, hq'⟩
      obtain ⟨i', hi', hs'⟩ := idealAnswer_some I k hex
      have := hI _ _ _ _ _ hq' hi'
      subst this
      rw [hq'] at hi'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hi'
      exact opt_eq _ _ rfl hs' (by simp [hi'])
  · rw [comb_none12 _ _ k _ (findKey_none _ k h1) h2]
    by_cases h3 : ∃ i v, I i = some (k, v)
    · obtain ⟨i, v, hi⟩ := h3
      have hiS : i ∉ St := by
        intro hiS
        obtain ⟨p, hp⟩ := hA.2.2 i hiS
        exact h1 ⟨p, v, by simp [placeArr, hp, hi]⟩
      have hd : dropS St I i = some (k, v) := by simp [dropS, hiS, hi]
      obtain ⟨i1, hi1, hs1⟩ := idealAnswer_some (dropS St I) k ⟨i, v, hd⟩
      obtain ⟨i2, hi2, hs2⟩ := idealAnswer_some I k ⟨i, v, hi⟩
      have e1 := (dropS_distinct St I hI) _ _ _ _ _ hi1 hd
      have e2 := hI _ _ _ _ _ hi2 hi
      subst e1; subst e2
      rw [hd] at hi1; rw [hi] at hi2
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hi1 hi2
      exact opt_eq _ _ hs1 hs2 (by rw [← hi1, ← hi2])
    · rw [idealAnswer_none I k h3, idealAnswer_none]
      rintro ⟨i, v, hi⟩
      unfold dropS at hi; split_ifs at hi
      exact h3 ⟨i, v, hi⟩

theorem comb_none {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (x : Option (Word w)) :
    combAnswer S₁ S₂ none x = x := rfl

/-! ## The lookup phase -/

section hybrid

variable (M : Machine w K) (fuel j m₁ : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
  (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)

/-- Hybrid outcome: stash `S₁`, table part from `J` in input order `π`. -/
noncomputable def GX (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (J : Fin n → Elem w)
    (π : Equiv.Perm (Fin n)) (h : LHist w) : Option (OutcomeX w n m₁ 0) :=
  some (tb, S₁, S₂, h, unvisited J (queried a h) ∘ π, te)

noncomputable def kontX (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) :
    Option (Regs w K × Mem w × LHist w) → PMF (Option (OutcomeX w n m₁ 0))
  | none => PMF.pure none
  | some (r2, m2, h) => (M.run O fuel (setIn r2 extractCmd) m2).map fun
      | none => none
      | some (_, m3, te') => some (tb, S₁, S₂, h, readArr n m3, te')

variable {M fuel j m₁ H tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}

theorem lookupCmdX_some {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w)
    (k : Word w) : ∃ c : Word w, (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) ∧
      lookupCmdX S₁ S₂ (some k) = ![Word.ofNat w 1, k, c] := by
  have h2 : (findKey S₂ k).isSome = false := by
    unfold findKey; rw [dif_neg (by rintro ⟨i, -⟩; exact i.elim0)]; rfl
  simp only [lookupCmdX, h2]
  split_ifs
  · exact ⟨_, Or.inr rfl, rfl⟩
  · simp at *
  · exact ⟨_, Or.inl rfl, rfl⟩

theorem lookupsX_eq (hw : 2 ≤ w)
    (S : SpecX M fuel j m₁ H Rep Good St tb te LT) (ha : Valid a) (O : Oracle w)
    (π : Equiv.Perm (Fin n)) (St0 : Finset (Fin n)) (S₁ : Fin m₁ → Elem w)
    (hS₁ : StashOK a.input St0 S₁) (S₂ : Fin 0 → Elem w) :
    ∀ T (h : LHist w) r m, Rep O (unvisited (dropS St0 a.input) (queried a h) ∘ π) r m →
      (realLookupsX M fuel O a S₁ S₂ T r m h).bind (kontX M fuel m₁ tb O S₁ S₂) =
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T h).map
          (GX m₁ tb te a S₁ S₂ (dropS St0 a.input) π) := by
  set J := dropS St0 a.input
  have hJ : DistinctKeys J := dropS_distinct St0 a.input ha.1
  intro T
  induction T with
  | zero =>
    intro h r m hR
    obtain ⟨r', m', hrun, hread⟩ := S.extract O _ r m hR
    simp only [realLookupsX, PMF.pure_bind, kontX, hrun, OblivRAMLib.realP, PMF.pure_map]
    rw [hread]; rfl
  | succ T ih =>
    intro h r m hR
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    cases hq : a.next h with
    | some k =>
      obtain ⟨c, hc, hcmd⟩ := lookupCmdX_some S₁ S₂ k
      obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O _ r m k c hc hR
      rw [idealAnswer_unv _ hJ _ _ _ (hkq k hq), unvisited_comp_snoc] at *
      have hR2 : Rep O (unvisited J (queried a (nx j LT a h (H O k))) ∘ π) r' m' := by
        unfold nx; rw [queried_snoc, hq]; exact hR'
      simp only [realLookupsX, hq, hcmd, hrun, PMF.pure_bind, OblivRAMLib.realP]
      rw [← ih _ r' m' hR2]
      unfold nx; rw [hans, hq, comb_ok a.input ha.1 St0 S₁ hS₁ S₂ k]
    | none =>
      obtain ⟨f, hrun, hf⟩ := S.lookupNone O _ r m hR
      have hcmd : lookupCmdX S₁ S₂ (none : Option (Word w)) = lookupCmd none := rfl
      simp only [realLookupsX, hq, hcmd, hrun, OblivRAMLib.realP, PMF.bind_map, PMF.map_bind,
        PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      simp only [Function.comp, PMF.pure_bind]
      have hR2 : Rep O (unvisited J (queried a (nx j LT a h b)) ∘ π) (f b).1 (f b).2 := by
        unfold nx; rw [queried_snoc, hq, ← unvisited_comp_snoc]
        have := (hf b).2
        rwa [show unvisited (unvisited J (queried a h) ∘ π) [none] =
          unvisited J (queried a h) ∘ π from by
            rw [unvisited_comp_snoc]; funext i; simp only [Function.comp]
            unfold unvisited; rcases J (π i) with _ | ⟨k, v⟩ <;> simp] at *
      rw [← ih _ _ _ hR2]
      unfold nx; rw [(hf b).1, hq]; rfl

end hybrid

end OblivRAMLib2.SecX

end


-- ===== Solutions.OblivRAMLib2.CkStashLaw =====
section

/-! # OblivRAMLib2.CkStashLaw — the exported stash is the spread of `lidx`

If the active positions (those `p` with `π p ∈ St`) are enumerated in increasing order by
`e` on `[0, |St|)`, then putting, in each chosen slot `k`, the active element of rank
`#{k' < k chosen}` is `placeArr I (toFunL (spreadL bits (lidx π St)))` (`stash_match`). -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivRAMLib2.SecXComb

theorem filter_eq_ofFn {n c : ℕ} (P : Fin n → Prop) [DecidablePred P] (e : Fin n → Fin n)
    (hc : c ≤ n) (hP : ∀ q : Fin n, P (e q) ↔ q.val < c)
    (hmono : ∀ q q' : Fin n, q < q' → q'.val < c → e q < e q') (he : Function.Bijective e) :
    (List.finRange n).filter (fun p => decide (P p)) =
      List.ofFn (fun j : Fin c => e (Fin.castLE hc j)) := by
  apply List.Subset.antisymm_of_pairwise (r := (· < ·))
  · exact (List.pairwise_lt_finRange n).filter _
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact hmono _ _ hij j.2
  · intro p hp
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hp
    obtain ⟨q, rfl⟩ := he.2 p
    have := (hP q).1 hp
    rw [List.mem_ofFn]
    exact ⟨⟨q, this⟩, rfl⟩
  · intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact (hP _).2 (by simp)

theorem spreadL_getD {α : Type*} : ∀ (bs : List Bool) (xs : List α) (k : ℕ),
    (spreadL bs xs).getD k none =
      if bs.getD k false = true then xs[(bs.take k).count true]? else none
  | [], xs, k => by simp [spreadL]
  | true :: bs, x :: xs, 0 => by simp [spreadL]
  | true :: bs, x :: xs, k + 1 => by
    simp only [spreadL, List.getD_cons_succ, List.take_succ_cons, List.count_cons_self]
    rw [spreadL_getD bs xs k]
    split_ifs <;> simp
  | true :: bs, [], k => by
    have : ∀ (l : List Bool) j, (spreadL l ([] : List α)).getD j none = none := by
      intro l
      induction l with
      | nil => intro j; simp [spreadL]
      | cons b l ih =>
        intro j
        cases b <;> cases j <;>
          simp only [spreadL, List.getD_cons_succ, List.getD_cons_zero, ih]
    rw [this]; split_ifs <;> simp
  | false :: bs, xs, 0 => by simp [spreadL]
  | false :: bs, xs, k + 1 => by
    simp only [spreadL, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
    rw [spreadL_getD bs xs k]
    simp

theorem rkB_succ (B : ℕ → Bool) (k : ℕ) :
    rkB B (k + 1) = rkB B k + (if B k = true then 1 else 0) := by
  unfold rkB
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

theorem count_take_succ (bs : List Bool) (k : ℕ) :
    (bs.take (k + 1)).count true = (bs.take k).count true + (if bs.getD k false = true then 1 else 0) := by
  rw [List.take_add_one, List.count_append]
  by_cases hk : k < bs.length
  · rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, Option.getD_some]
    cases bs[k] <;> simp
  · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    simp

theorem rkB_take (bs : List Bool) : ∀ k, rkB (fun k => bs.getD k false) k = (bs.take k).count true
  | 0 => by simp [rkB]
  | k + 1 => by rw [rkB_succ, count_take_succ, rkB_take bs k]

theorem count_take_lt (bs : List Bool) (k : ℕ) (hk : bs.getD k false = true) :
    (bs.take k).count true < bs.count true := by
  have hlen : k < bs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hk
    simp at hk
  have e := List.take_append_drop (k + 1) bs
  have h1 : (bs.take (k + 1)).count true = (bs.take k).count true + 1 := by
    rw [count_take_succ, if_pos hk]
  have h2 : bs.count true = (bs.take (k + 1)).count true + (bs.drop (k + 1)).count true := by
    conv_lhs => rw [← e]
    rw [List.count_append]
  omega

/-- The stash produced by the export circuit, in `SecX` form. -/
theorem stash_match {n m : ℕ} {w : ℕ} (I : Fin n → OblivHT.Elem w) (π : Equiv.Perm (Fin n))
    (St : Finset (Fin n)) (e : Fin n → Fin n) (he : Function.Bijective e)
    (hP : ∀ q : Fin n, π (e q) ∈ St ↔ q.val < St.card)
    (hmono : ∀ q q' : Fin n, q < q' → q'.val < St.card → e q < e q')
    (bits : List Bool) (hv : VL m St.card bits) (k : ℕ) (hk : k < m) :
    (if h : bits.getD k false = true then
        some (π (e ⟨rkB (fun k => bits.getD k false) k, by
          have := count_take_lt bits k h; rw [rkB_take]; have := St.card_le_univ; simp at this
          rw [hv.2] at *; omega⟩)) else none) =
      toFunL (m := m) (spreadL bits (lidx π St)) ⟨k, hk⟩ := by
  classical
  have hc : St.card ≤ n := by have := St.card_le_univ; simpa using this
  have hl : lidx π St = List.ofFn (fun j : Fin St.card => π (e (Fin.castLE hc j))) := by
    unfold lidx
    rw [filter_eq_ofFn (fun p => π p ∈ St) e hc hP hmono he, List.map_ofFn]
    rfl
  unfold toFunL
  simp only
  rw [spreadL_getD, hl]
  split_ifs with h
  · have hlt := count_take_lt bits k h
    rw [hv.2] at hlt
    rw [List.getElem?_ofFn]
    simp only [rkB_take]
    rw [dif_pos hlt]
    rfl
  · rfl

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkxSpec =====
section

/-! # OblivRAMLib2.CkxSpec — the Cuckoo-table machine meets `TwoChoice.Spec` -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxSpec

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
open OblivRAMLib.CExt OblivRAMLib.CkWin OblivRAMLib.CkPlace OblivRAMLib.CkBuild OblivRAMLib.CkGood
open OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT

variable {w : ℕ}

theorem hm_rec (d j : ℕ) (O : Oracle w) (m : Mem w) : ∀ N i, i < N →
    hm d j O m N (cl d (2 * i) 5) = hv j O m i 0 ∧ hm d j O m N (cl d (2 * i + 1) 5) = hv j O m i 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    simp only [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · obtain ⟨a, b⟩ := hm_rec d j O m N i h
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by unfold cl; omega), Function.update_of_ne (by unfold cl; omega), a]
      · rw [Function.update_of_ne (by unfold cl; omega), Function.update_of_ne (by unfold cl; omega), b]
    · refine ⟨?_, by rw [Function.update_self]⟩
      rw [Function.update_of_ne (by unfold cl; omega), Function.update_self]

theorem loadArr_cell {n : ℕ} (X : Fin n → Elem w) (i : Fin n) (c : Fin 3) :
    loadArr X (3 * i + c) = encElem (X i) c := by
  have h : 3 * (i : ℕ) + c < 3 * n := by have := i.2; have := c.2; omega
  simp only [loadArr, dif_pos h]
  have e1 : (⟨(3 * (i : ℕ) + c) / 3, by omega⟩ : Fin n) = i := Fin.ext (by
    show (3 * (i : ℕ) + c) / 3 = i; have := c.2; omega)
  have e2 : (⟨(3 * (i : ℕ) + c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c :=
    Fin.ext (by show (3 * (i : ℕ) + c) % 3 = c; have := c.2; omega)
  rw [e1, e2]

theorem loadArr_high {n : ℕ} (X : Fin n → Elem w) (a : ℕ) (h : 3 * n ≤ a) :
    loadArr X a = Word.zero w := by
  simp only [loadArr, dif_neg (show ¬ a < 3 * n by omega)]

theorem key_cell {n : ℕ} (X : Fin n → Elem w) (i : Fin n) :
    loadArr X (3 * i + 1) = keyOf (X i) := by
  have := loadArr_cell X i 1
  simp only [Fin.val_one] at this
  rw [this]
  rcases X i with _ | ⟨k, v⟩ <;> rfl

/-- After the hash loop, the build circuit establishes `TabRep` (when `GoodC` holds). -/
theorem build_rep {n : ℕ} (j P sp s L : ℕ) (hw1 : 2 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w)
    (hP : 0 < P) (hPj : 2 * P = 2 ^ j) (hsp : sp ≤ 2 * n) (hsp2 : 2 * s ≤ sp ∨ n ≤ sp)
    (hL : n < 2 ^ L) (O : Oracle w) (X : Fin n → Elem w) (hG : GoodC j s O X) :
    TabRep (3 * n) (2 * P) sp X (bOf j O X)
      (OptCompactLib.runD (buildC (3 * n + 4 * (6 * P + 3) + 4 * sp) n P sp (3 * n) L)
        (hm (3 * n + 4 * (6 * P + 3) + 4 * sp) j O (loadArr X) n)) := by
  set d := 3 * n + 4 * (6 * P + 3) + 4 * sp
  have hone : (wN w 1 : Word w) ≠ Word.zero w := by
    intro h; have := congrArg Fin.val h; rw [wN_val (by omega)] at this
    simp [Word.zero] at this
  apply build_spec d P sp (3 * n) L s hw1 hw2 hP hsp hsp2 le_rfl le_rfl hL X (bOf j O X)
  · intro i t; rw [hPj]; unfold bOf; split_ifs <;> exact Fin.isLt _
  · exact goodC_defic j s O X hG
  · intro i
    rw [hm_low _ _ _ _ _ _ (by omega), hm_low _ _ _ _ _ _ (by omega),
      hm_low _ _ _ _ _ _ (by omega)]
    exact ⟨by simpa using loadArr_cell X i 0, by simpa using loadArr_cell X i 1,
      by simpa using loadArr_cell X i 2⟩
  · intro i t
    obtain ⟨a, b⟩ := hm_rec d j O (loadArr X) n i i.2
    have ht : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
    rcases ht with ht | ht
    · have : t = 0 := Fin.ext ht
      subst this
      simp only [Fin.val_zero, add_zero]; rw [a]
      simp only [hv, bOf, key_cell, if_true, hsh]; rfl
    · have : t = 1 := Fin.ext ht
      subst this
      simp only [Fin.val_one]; rw [b]
      simp only [hv, bOf, key_cell, one_ne_zero, if_false, hsh]; rfl
  · intro z hz
    rw [hm_low _ _ _ _ _ _ (by omega), loadArr_high X _ (by omega)]
    exact hone.symm

end OblivRAMLib2.CkxSpec

end


-- ===== Solutions.OblivRAMLib2.CkxLook =====
section

/-! # OblivRAMLib2.CkxLook — `TabRep` after a lookup zeroes the matching flags -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxLook

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace

variable {w n : ℕ}

section tab

variable (T0 B sp : ℕ) (X : Fin n → Elem w) (b b' : Fin n → Fin 2 → ℕ) (m : Mem w) (k : Word w)
  (Zs : ℕ → Prop) [DecidablePred Zs]
  (hT : TabRep T0 B sp X b m)
  (hZ : ∀ a, Zs a → ∃ z, z < 3 * B + 3 + sp ∧ a = T0 + 4 * z ∧ m a = wN w 1 ∧ m (a + 1) = k)
  (hC : ∀ z, z < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 → m (T0 + 4 * z + 1) = k →
    Zs (T0 + 4 * z))
include hT hZ hC

theorem tab_after (hone : wN w 1 ≠ Word.zero w)
    (hbb : ∀ i, unvisited X [some k] i ≠ none → b' i = b i) :
    TabRep T0 B sp (unvisited X [some k]) b'
      (fun a => if Zs a then Word.zero w else m a) := by
  classical
  obtain ⟨R1, R2, R3⟩ := hT
  have hc : ∀ z c, 1 ≤ c → c < 4 →
      (if Zs (T0 + 4 * z + c) then Word.zero w else m (T0 + 4 * z + c)) = m (T0 + 4 * z + c) :=
    fun z c h1 h4 => if_neg (fun h => by obtain ⟨z', -, he, -⟩ := hZ _ h; omega)
  have hf : ∀ z, (if Zs (T0 + 4 * z) then Word.zero w else m (T0 + 4 * z)) = wN w 1 →
      ¬ Zs (T0 + 4 * z) ∧ m (T0 + 4 * z) = wN w 1 := by
    intro z h
    by_cases hz : Zs (T0 + 4 * z)
    · rw [if_pos hz] at h; exact absurd h.symm hone
    · rw [if_neg hz] at h; exact ⟨hz, h⟩
  refine ⟨fun z hz hfl => ?_, fun z z' hz hz' hfl hfl' he => ?_, fun i hi => ?_⟩
  · obtain ⟨hnz, hfl⟩ := hf z hfl
    simp only [hc z 1 le_rfl (by norm_num), hc z 2 (by norm_num) (by norm_num),
      hc z 3 (by norm_num) (by norm_num)]
    obtain ⟨h, hX, hbin⟩ := R1 z hz hfl
    have hk : m (T0 + 4 * z + 1) ≠ k := fun e => hnz (hC z hz hfl e)
    have hU : unvisited X [some k] ⟨_, h⟩ = some (m (T0 + 4 * z + 1), m (T0 + 4 * z + 2)) :=
      (unvisited_some X _ _ _ _).mpr ⟨hX, by simpa using hk⟩
    refine ⟨h, hU, ?_⟩
    rw [hbb _ (by rw [hU]; simp)]; exact hbin
  · obtain ⟨-, hfl⟩ := hf z hfl
    obtain ⟨-, hfl'⟩ := hf z' hfl'
    simp only [hc z 3 (by norm_num) (by norm_num), hc z' 3 (by norm_num) (by norm_num)] at he
    exact R2 z z' hz hz' hfl hfl' he
  · obtain ⟨⟨k', v⟩, hU⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨hXi, hk'⟩ := (unvisited_some X _ _ _ _).mp hU
    obtain ⟨z, hz, hfl, hidx⟩ := R3 i (by rw [hXi]; simp)
    refine ⟨z, hz, ?_, by simp only [hc z 3 (by norm_num) (by norm_num)]; exact hidx⟩
    have hnz : ¬ Zs (T0 + 4 * z) := by
      intro hZz
      obtain ⟨h, hX, -⟩ := R1 z hz hfl
      obtain ⟨z', -, he, -, hkk⟩ := hZ _ hZz
      have : (⟨_, h⟩ : Fin n) = i := Fin.ext hidx
      rw [this, hXi] at hX
      simp only [Option.some.injEq, Prod.mk.injEq] at hX
      apply hk'; simp [hX.1, hkk]
    show (if Zs (T0 + 4 * z) then Word.zero w else m (T0 + 4 * z)) = wN w 1
    rw [if_neg hnz]; exact hfl

/-- The scan finds a match iff `k` is a key of `X`, and then reads its value. -/
theorem found_iff : (∃ a, Zs a) ↔ ∃ i v, X i = some (k, v) := by
  obtain ⟨R1, -, R3⟩ := hT
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, hz, rfl, hfl, hk⟩ := hZ a ha
    obtain ⟨h, hX, -⟩ := R1 z hz hfl
    exact ⟨_, _, by rw [hX, hk]⟩
  · rintro ⟨i, v, hi⟩
    obtain ⟨z, hz, hfl, hidx⟩ := R3 i (by rw [hi]; simp)
    obtain ⟨h, hX, -⟩ := R1 z hz hfl
    have : (⟨_, h⟩ : Fin n) = i := Fin.ext hidx
    rw [this, hi] at hX
    simp only [Option.some.injEq, Prod.mk.injEq] at hX
    exact ⟨_, hC z hz hfl hX.1.symm⟩

theorem value_of (hD : DistinctKeys X) (a : ℕ) (ha : Zs a) (i : Fin n) (v : Word w)
    (hi : X i = some (k, v)) : m (a + 2) = v := by
  obtain ⟨R1, -, -⟩ := hT
  obtain ⟨z, hz, rfl, hfl, hk⟩ := hZ a ha
  obtain ⟨h, hX, -⟩ := R1 z hz hfl
  rw [hk] at hX
  have := hD _ _ _ _ _ hX hi
  rw [this, hi] at hX
  simp only [Option.some.injEq, Prod.mk.injEq] at hX
  exact hX.2.symm

end tab

end OblivRAMLib2.CkxLook

end


-- ===== Solutions.OblivRAMLib2.CkxLook2 =====
section

/-! # OblivRAMLib2.CkxLook2 — layout of the scanned slots; register frame of the scan -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxLook

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace OblivRAMLib2.CkxMach
open OblivRAMLib2.Embed3

variable {w n : ℕ}

def lay (j T0 P sp : ℕ) : CLook4.Lay := ⟨j, T0, T0 + 4 * (6 * P + 3), T0 + 4 * (6 * P), sp⟩

theorem slot_z (j T0 P sp b0 b1 i : ℕ) (hb0 : b0 < 2 * P) (hb1 : b1 < 2 * P) (hi : i < sp + 6) :
    ∃ z, z < 6 * P + 3 + sp ∧ CLook4.slotBase (lay j T0 P sp) b0 b1 i = T0 + 4 * z := by
  simp only [CLook4.slotBase, lay]
  split_ifs with h1 h2 h3
  · exact ⟨3 * b0 + i, by omega, rfl⟩
  · exact ⟨6 * P + (i - 3), by omega, by omega⟩
  · exact ⟨3 * b1 + (i - 3), by omega, rfl⟩
  · exact ⟨6 * P + 3 + (i - 6), by omega, by omega⟩

theorem slot_cover (j T0 P sp b0 b1 z : ℕ) (hz : z < 6 * P + 3 + sp)
    (h : (z < 3 * (2 * P) ∧ (z / 3 = b0 ∨ z / 3 = b1)) ∨ 3 * (2 * P) + 3 ≤ z) :
    ∃ i, i < sp + 6 ∧ CLook4.slotBase (lay j T0 P sp) b0 b1 i = T0 + 4 * z := by
  simp only [CLook4.slotBase, lay]
  rcases h with ⟨hz6, h0 | h1⟩ | hs
  · refine ⟨z % 3, by omega, ?_⟩
    rw [if_pos (by omega)]; omega
  · by_cases hb : b1 = b0
    · refine ⟨z % 3, by omega, ?_⟩
      rw [if_pos (by omega)]; omega
    · refine ⟨3 + z % 3, by omega, ?_⟩
      rw [if_neg (by omega), if_pos (by omega), if_neg hb]; omega
  · refine ⟨6 + (z - (6 * P + 3)), by omega, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]; omega

theorem stC_keep (L : CLook4.Lay) (p : Rg w × Mem w) (x : Fin (960 + 3))
    (hx : x ≠ iP ∧ x ≠ iI ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧ x ≠ iF ∧ x ≠ iA) :
    ∀ j, (CLook4.stC L p j).1 x = p.1 x
  | 0 => rfl
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
    simp only [CLook4.stC, CLook4.bodyC, CLook4.afterC, rd]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h7,
      Function.update_of_ne h6, Function.update_of_ne h1, Function.update_of_ne h5,
      Function.update_of_ne h1, Function.update_of_ne h4, Function.update_of_ne h1,
      Function.update_of_ne h3]
    exact stC_keep L p x ⟨h1, h2, h3, h4, h5, h6, h7⟩ j

def Rep (j T0 P sp : ℕ) (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w) : Prop :=
  RegOK r ∧ TabRep T0 (2 * P) sp X (CkGood.bOf j O X) m ∧ DistinctKeys X

theorem regs_keep (L : CLook4.Lay) (r : Rg w) (m : Mem w) (B0 B1 : Fin (2 ^ L.j)) (J : ℕ)
    (x : Fin (960 + 3)) (hx : x = iGh ∨ x = iJ ∨ x = iG) :
    CLook4.finL (CLook4.stC L (CLook4.r0Of L r B0 B1, m) J).1 x = r x := by
  have hne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ iP ∧ x ≠ iI ∧ x ≠ iF ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧
      x ≠ iA ∧ x ≠ CLook4.iQ ∧ x ≠ CLook4.iB0 ∧ x ≠ CLook4.iB1 := by
    rcases hx with rfl | rfl | rfl <;> decide
  obtain ⟨n0, n1, n2, nP, nI, nF, nV0, nV1, nV2, nA, nQ, nB0, nB1⟩ := hne
  simp only [CLook4.finL]
  rw [Function.update_of_ne nF, Function.update_of_ne nI, Function.update_of_ne nP,
    Function.update_of_ne n2, Function.update_of_ne n1, Function.update_of_ne n0,
    stC_keep L _ x ⟨nP, nI, nV0, nV1, nV2, nF, nA⟩ J]
  show CLook4.r0Of L r B0 B1 x = r x
  unfold CLook4.r0Of CLook4.start
  rw [Function.update_of_ne nP, Function.update_of_ne n2, Function.update_of_ne nQ,
    Function.update_of_ne nB1, Function.update_of_ne nP, Function.update_of_ne nB0]

theorem distinct_unv (X : Fin n → Elem w) (hD : DistinctKeys X) (Q : List (Option (Word w))) :
    DistinctKeys (unvisited X Q) := by
  intro i i' k v v' h h'
  exact hD i i' k v v' ((unvisited_some X Q i k v).mp h).1 ((unvisited_some X Q i' k v').mp h').1

theorem bOf_unv (j : ℕ) (O : Oracle w) (X : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n)
    (h : unvisited X Q i ≠ none) : CkGood.bOf j O (unvisited X Q) i = CkGood.bOf j O X i := by
  rcases unvisited_none_or X Q i with e | e
  · exact absurd e h
  · funext t; unfold CkGood.bOf; rw [e]

end OblivRAMLib2.CkxLook

end


-- ===== Solutions.OblivRAMLib2.CkxBuildA =====
section

/-! # OblivRAMLib2.CkxBuildA — helpers for the build field of the large-regime spec

* `map_congr_supp`: `PMF.map` only depends on the function on the support.
* `step_zero_iff`, `iter_zero_iff`: peeling never creates or removes empty slots.
* `tabRep_congr_b`: `TabRep` depends on the bins of real elements only.
* `wB_frame`, `wB_at`: the sampler's writes.
* `grec_congr`: `GRec` depends on the record region only. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
open OblivRAMLib2.CkxMach OblivRAMLib.CkPeel OblivRAMLib.CkPlace OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib2.CkShrink

theorem map_congr_supp {α β : Type*} (p : PMF α) (f g : α → β) (h : ∀ x ∈ p.support, f x = g x) :
    p.map f = p.map g := by
  ext y; simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

section peel

variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)

theorem step_zero_iff (st : Fin n → ℕ) (i : Fin n) : step b st i = 0 ↔ st i = 0 := by
  unfold step; split_ifs with h1 <;> simp [h1]

theorem iter_zero_iff (st : Fin n → ℕ) (i : Fin n) : ∀ R, iter b R st i = 0 ↔ st i = 0
  | 0 => Iff.rfl
  | R + 1 => by rw [iter_succ', step_zero_iff, iter_zero_iff st i R]

end peel

theorem tabRep_congr_b {w n : ℕ} (T0 B sp : ℕ) (X : Fin n → Elem w) (b b' : Fin n → Fin 2 → ℕ)
    (m : ℕ → Word w) (h : TabRep T0 B sp X b m) (hb : ∀ i, X i ≠ none → b i = b' i) :
    TabRep T0 B sp X b' m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz hz1 => ?_, h2, h3⟩
  obtain ⟨hl, hX, hc⟩ := h1 z hz hz1
  refine ⟨hl, hX, ?_⟩
  rw [← hb _ (by rw [hX]; simp)]; exact hc

variable {w : ℕ}

theorem wB_frame (bA : ℕ) : ∀ (bits : List Bool) (k : ℕ) (mem : Mem w) (x : ℕ),
    (x < bA + k ∨ bA + k + bits.length ≤ x) → wB bA mem k bits x = mem x
  | [], _, _, _, _ => rfl
  | b :: l, k, mem, x, hx => by
    simp only [wB]
    rw [wB_frame bA l (k + 1) _ x (by simp at hx; omega), Function.update_of_ne (by simp at hx; omega)]

theorem wB_at (bA : ℕ) : ∀ (bits : List Bool) (k : ℕ) (mem : Mem w) (i : ℕ), i < bits.length →
    wB bA mem k bits (bA + k + i) = bitW (bits.getD i false)
  | [], _, _, _, h => absurd h (by simp)
  | b :: l, k, mem, 0, _ => by
    simp only [wB]
    rw [wB_frame bA l (k + 1) _ _ (by omega), add_zero, Function.update_self]; rfl
  | b :: l, k, mem, i + 1, h => by
    simp only [wB]
    rw [show bA + k + (i + 1) = bA + (k + 1) + i by ring, wB_at bA l (k + 1) _ i (by simpa using h)]
    rfl

theorem grec_congr {n : ℕ} (d : ℕ) (K V : Fin n → Word w) (b : Fin n → Fin 2 → ℕ)
    (st : Fin n → ℕ) (e : Fin n → Fin n) (mem mem' : ℕ → Word w) (h : GRec d K V b st e mem)
    (hm : ∀ x, d ≤ x → x < d + 32 * n → mem' x = mem x) : GRec d K V b st e mem' := by
  intro q t
  have hq := q.2; have ht := t.2
  have a : ∀ c, c < 16 → mem' (cl d (2 * q + t) c) = mem (cl d (2 * q + t) c) := fun c hc =>
    hm _ (by unfold cl; omega) (by unfold cl; omega)
  obtain ⟨h1, h2, h3, h5, h6, h9⟩ := h q t
  exact ⟨(a 1 (by norm_num)).trans h1, (a 2 (by norm_num)).trans h2, (a 3 (by norm_num)).trans h3,
    (a 5 (by norm_num)).trans h5, (a 6 (by norm_num)).trans h6, (a 9 (by norm_num)).trans h9⟩

theorem vl_of_supp (m c : ℕ) (hc : c ≤ m) (bits : List Bool) (h : bits ∈ (seqSub m c).support) :
    VL m c bits := by
  by_contra hv
  have := seqSub_apply m c hc bits
  rw [if_neg hv] at this
  exact (PMF.mem_support_iff _ _).mp h this

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkxBuildB =====
section

/-! # OblivRAMLib2.CkxBuildB — the build field of `SpecX` for the large-regime machine

Layout: input `[0,3n)`, exported stash `[3n, 3n+3m)`, table at `3n+3m`, records at
`dX = 3n+3m+4(6P+3)`, export scratch at `dX+16(2n+P)`, sampler bits at `bAX`, count cell `aCX`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
open OblivRAMLib2.CkxMach OblivRAMLib.CkPeel OblivRAMLib.CkPlace OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib2.CkShrink OblivRAMLib2.SecX OblivRAMLib2.CkxSpec

variable {w : ℕ}

def dX (n m P : ℕ) : ℕ := 3 * n + 3 * m + 4 * (6 * P + 3)
def bAX (n m P : ℕ) : ℕ := dX n m P + 16 * (2 * n + P) + 16 * m
def aCX (n m P : ℕ) : ℕ := bAX n m P + m

noncomputable def cB1X (n P s m : ℕ) : Circ w := b1C (dX n m P) n P s (Rof n s) m (aCX n m P)
noncomputable def cB2X (n P m : ℕ) : Circ w := b2C (dX n m P) n P m

/-- The stash: elements still active after the peeling rounds. -/
noncomputable def StX {n : ℕ} (j R : ℕ) (O : Oracle w) (I : Fin n → Elem w) : Finset (Fin n) :=
  Finset.univ.filter fun i => iter (CkGood.bOf j O I) R (st0X I) i = 1

noncomputable def tbX (n P s m : ℕ) : Trace :=
  hashTr n (dX n m P) ++ circTrace (cB1X (w := w) n P s m) ++ [(false, aCX n m P)] ++
    sTr (bAX n m P) 0 m ++ circTrace (cB2X (w := w) n P m)

noncomputable def FX (n P s m : ℕ) : ℕ :=
  (n * 5 + 1 + (2 * OblivCircuit.Circuit.cost (cB1X (w := w) n P s m) +
    (cB1X (w := w) n P s m).length + 1) + 1) + (2 * m + 1) +
    (2 * OblivCircuit.Circuit.cost (cB2X (w := w) n P m) + (cB2X (w := w) n P m).length + 1 + 1)

theorem build_X (Ly : CLook4.Lay) (cE : Circ w) (n s j P m : ℕ) (hw5 : 5 ≤ w)
    (hw1 : 4 * n + 8 ≤ 2 ^ w) (hw2 : 2 * P + 8 ≤ 2 ^ w) (hP : 0 < P) (hPj : 2 * P = 2 ^ j)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hms : min (4 * (s + 1)) n ≤ m)
    (hlen1 : (cB1X (w := w) n P s m).length < 2 ^ w * 2 ^ w)
    (hlen2 : (cB2X (w := w) n P m).length < 2 ^ w * 2 ^ w)
    (fuel : ℕ) (hF : FX (w := w) n P s m ≤ fuel)
    (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (hD : DistinctKeys I)
    (hG : CuckooHT.GoodC j s O I) :
    ∃ μ : PMF (Rg w × Mem w),
      (cX Ly n (dX n m P) j m (aCX n m P) (bAX n m P) (cB1X n P s m) (cB2X n P m) cE).run O fuel
        (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
        μ.map (fun x => some (x.1, x.2, tbX (w := w) n P s m)) ∧
      (∀ x ∈ μ.support, CkxLook.Rep j (3 * n + 3 * m) P 0 O
        (dropS (StX j (Rof n s) O I) I ∘ π) x.1 x.2) ∧
      μ.map (fun x => OblivHT2.readArrAt (3 * n) m x.2) = stashLaw m I (StX j (Rof n s) O I) π := by
  classical
  have hw3 : 3 ≤ w := by omega
  set X := I ∘ π with hX
  set d := dX n m P with hd
  set bA := bAX n m P with hbA
  set aC := aCX n m P with haC
  set R := Rof n s with hR
  set b := CkGood.bOf j O X with hbdef
  set st := iter b R (st0X X) with hstdef
  set St := StX j R O I with hStdef
  have hGX := CkGood.goodC_perm j s O I π hG
  have hdef := CkGood.goodC_defic j s O X hGX
  set mem := hm d j O (loadArr X) n with hmem
  have hone : (wN w 1 : Word w) ≠ Word.zero w := by
    intro h; have := congrArg Fin.val h; rw [wN_val (by omega)] at this
    simp [Word.zero] at this
  have hb5 : ∀ (i : Fin n) (t : Fin 2), mem (cl d (2 * i + t) 5) = wN w (b i t) := by
    intro i t
    rw [hmem]
    obtain ⟨a, b'⟩ := hm_rec d j O (loadArr X) n i i.2
    have ht : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
    rcases ht with ht | ht
    · have : t = 0 := Fin.ext ht
      subst this
      simp only [Fin.val_zero, add_zero]; rw [a]
      simp only [hv, b, CkGood.bOf, key_cell, if_true, TwoChoice.hsh]; rfl
    · have : t = 1 := Fin.ext ht
      subst this
      simp only [Fin.val_one]; rw [b']
      simp only [hv, b, CkGood.bOf, key_cell, one_ne_zero, if_false, TwoChoice.hsh]; rfl
  have hin : ∀ i : Fin n, mem (3 * i) = encElem (X i) 0 ∧
      mem (3 * i + 1) = encElem (X i) 1 ∧ mem (3 * i + 2) = encElem (X i) 2 := by
    intro i
    rw [hmem, hm_low _ _ _ _ _ _ (by unfold dX at hd; omega), hm_low _ _ _ _ _ _ (by unfold dX at hd; omega),
      hm_low _ _ _ _ _ _ (by unfold dX at hd; omega)]
    exact ⟨by simpa using loadArr_cell X i 0, by simpa using loadArr_cell X i 1,
      by simpa using loadArr_cell X i 2⟩
  have hbnd : ∀ i t, b i t < 2 * P := by
    intro i t; rw [hPj]; simp only [b, CkGood.bOf]; split_ifs <;> exact Fin.isLt _
  have hdd : 3 * n ≤ d := by rw [hd]; unfold dX; omega
  obtain ⟨e, he, hGR, hC, hcnt, hfr⟩ := b1_spec d P s R m aC hw1 hw2 hmn hm1
    (Or.inr (by rw [haC, hd]; unfold aCX bAX; omega)) hdd X b hbnd hdef mem hin hb5
  have hst1 : ∀ F : Finset (Fin n), (∀ i ∈ F, st0X X i = 1) → F.card ≤ (binsOf b F).card + s :=
    fun F hF => hdef F (fun i hi h => by have := hF i hi; simp [st0X, h] at this)
  have hnA : nAct st ≤ m := (nAct_Rof b s (st0X X) hst1).trans hms
  set mem1 := OptCompactLib.runD (cB1X (w := w) n P s m) mem with hmem1
  have hcnt' : (mem1 aC).val = nAct st := by
    rw [hmem1]; unfold cB1X; rw [← hd, ← haC, ← hR, hcnt]; exact min_eq_left hnA
  obtain ⟨RR, hRok, hrun⟩ := build_runX Ly n d j m aC bA (cB1X n P s m) (cB2X n P m) cE hw5
    (by omega) hdd (by omega) (det_b1C _ _ _ _ _ _ _) (arity_b1C _ _ _ _ _ _ _) hlen1
    (det_b2C _ _ _ _) (arity_b2C _ _ _ _) hlen2 O (loadArr X)
  have hstπ : st = iter (CkGood.bOf j O I) R (st0X I) ∘ π :=
    iter_perm (CkGood.bOf j O I) π (st0X I) R
  have hSt : ∀ p, π p ∈ St ↔ st p = 1 := by
    intro p; rw [hstπ]; simp [St, StX]
  have hcard : St.card = nAct st := by
    symm; unfold nAct
    apply Finset.card_bij (fun p _ => π p)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact (hSt p).2 hp
    · intro p _ p' _ h; exact π.injective h
    · intro i hi
      refine ⟨π.symm i, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hSt]; simpa using hi
  have hd' : d = 3 * n + 3 * m + 4 * (6 * P + 3) := by rw [hd]; rfl
  have hbA' : bA = d + 16 * (2 * n + P) + 16 * m := by rw [hbA, hd]; rfl
  have haC' : aC = bA + m := by rw [haC, hbA]; rfl
  have hst0 : ∀ i, st0X X i ≤ 1 := fun i => by unfold st0X; split_ifs <;> omega
  have hX0 : ∀ i, st i = 0 → X i = none := by
    intro i h
    have := (iter_zero_iff b (st0X X) i R).1 h
    unfold st0X at this; split_ifs at this with h0; exact h0
  have hX1 : ∀ i, st i ≠ 0 → X i = some (mem (3 * i + 1), mem (3 * i + 2)) := by
    intro i h
    have h' : st0X X i ≠ 0 := fun h0 => h ((iter_zero_iff b (st0X X) i R).2 h0)
    have hne : X i ≠ none := by intro hx; apply h'; unfold st0X; rw [if_pos hx]
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.ne_none_iff_exists'.mp hne
    rw [(hin i).2.1, (hin i).2.2, hkv]; rfl
  -- memory after the sampler
  have hB2 : ∀ (bits : List Bool) (hv : bits.length = m ∧ bits.count true = nAct st),
      TabRep (3 * n + 3 * m) (2 * P) 0 (dropA st X) b
        (OptCompactLib.runD (cB2X (w := w) n P m) (wB bA mem1 0 bits)) ∧
      (∀ k (hk : k < m), OblivHT2.readArrAt (3 * n) m
        (OptCompactLib.runD (cB2X (w := w) n P m) (wB bA mem1 0 bits)) ⟨k, hk⟩ =
        if h : (fun k => bits.getD k false) k = true then
          X (e ⟨rkB (fun k => bits.getD k false) k,
            lt_of_lt_of_le (by
              have := count_take_lt bits k h; rw [rkB_take]; rw [hv.2] at this; exact this)
              (nAct_le st)⟩)
        else none) := by
    intro bits hv
    have hfr1 : ∀ x, x < bA → wB bA mem1 0 bits x = mem1 x := fun x hx =>
      wB_frame bA bits 0 mem1 x (Or.inl (by omega))
    have hBc : ∀ k < m, (fun k => bits.getD k false) k = true →
        rkB (fun k => bits.getD k false) k < nAct st := by
      intro k _ h
      have := count_take_lt bits k h; rw [rkB_take]; rw [hv.2] at this; exact this
    have := b2_spec d P m hw1 hw2 hP hmn (by rw [hd]; unfold dX; omega) X
      (fun i => mem (3 * i + 1)) (fun i => mem (3 * i + 2)) b hbnd st
      (iter_le3' b (st0X X) (fun i => (hst0 i).trans (by norm_num)) R)
      (inv_iter b (st0X X) hst0 R) hX0 hX1 e he (wB bA mem1 0 bits)
      (grec_congr d _ _ b st e mem1 _ hGR (fun x _ hx => hfr1 x (by clear_value d bA aC; omega)))
      hC (fun k => bits.getD k false)
      (fun k hk => by
        have := wB_at bA bits 0 mem1 k (by rw [hv.1]; exact hk)
        rw [show d + 16 * (2 * n + P) + 16 * m + k = bA + 0 + k by rw [hbA, hd]; unfold bAX; ring,
          this]; rfl)
      hBc
      (fun z hz => by
        rw [hfr1 _ (by clear_value d bA aC; omega), hmem1]
        unfold cB1X
        rw [← hd, ← haC, ← hR, hfr _ (Or.inl (by clear_value d bA aC; omega))
          (by clear_value d bA aC; omega), hmem,
          hm_low _ _ _ _ _ _ (by clear_value d bA aC; omega), loadArr_high X _ (by omega)]
        exact hone.symm)
    exact ⟨this.1, fun k hk => this.2.1 k hk⟩
  have hdrop : dropA st X = dropS St I ∘ π := by
    funext i; simp only [dropA, dropS, Function.comp_apply, hSt i, X]
  refine ⟨(seqSub m (nAct st)).map (fun bits => (RR bits,
    OptCompactLib.runD (cB2X (w := w) n P m) (wB bA mem1 0 bits))), ?_, ?_, ?_⟩
  · rw [setIn_build, show fuel = (fuel - FX (w := w) n P s m) + FX (w := w) n P s m by omega]
    unfold FX
    rw [hrun, ← hmem, ← hmem1, hcnt', PMF.map_comp]; rfl
  · intro x hx
    rw [PMF.support_map] at hx
    obtain ⟨bits, hbits, rfl⟩ := hx
    have hv := vl_of_supp m (nAct st) hnA bits hbits
    refine ⟨hRok bits, ?_, fun i i' k v v' h h' =>
      π.injective (dropS_distinct St I hD _ _ _ _ _ h h')⟩
    rw [← hdrop]
    refine tabRep_congr_b _ _ _ _ b _ _ (hB2 bits hv).1 (fun i hi => ?_)
    funext t
    have : dropA st X i = X i := by
      unfold dropA at hi ⊢; split_ifs at hi ⊢ with h1; exact absurd rfl hi; rfl
    simp only [b, CkGood.bOf, this]
  · unfold stashLaw
    rw [PMF.map_comp, hcard]
    apply map_congr_supp
    intro bits hbits
    have hv := vl_of_supp m (nAct st) hnA bits hbits
    have hv' : VL m St.card bits := by rw [hcard]; exact hv
    funext ⟨k, hk⟩
    simp only [Function.comp_apply]
    rw [(hB2 bits hv).2 k hk]
    have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp he
    have hP' : ∀ q : Fin n, π (e q) ∈ St ↔ q.val < St.card := fun q => by
      rw [hSt, hcard]; exact hC.1 q
    have hmono : ∀ q q' : Fin n, q < q' → q'.val < St.card → e q < e q' := fun q q' h1 h2 =>
      hC.2 q q' h1 (by rw [← hcard]; exact h2)
    have hsm := stash_match I π St e hbij hP' hmono bits hv' k hk
    unfold OblivHT2.placeArr
    rw [← hsm]
    by_cases hbk : bits.getD k false = true
    · simp only [hbk, dif_pos]; rfl
    · simp only [hbk]; rfl

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkxLook3 =====
section

/-! # OblivRAMLib2.CkxLook3 — `Lookup k` meets the `TwoChoice.Spec` lookup field -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxLook

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace OblivRAMLib2.CkxMach
open OblivRAMLib2.Embed3

variable {w n : ℕ}

theorem lookup_spec (j T0 P sp : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : sp + 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w → M.step r = CLook4.lstep (lay j T0 P sp) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : (sp + 6) * 4 + 3 < f)
    (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w) (k : Word w)
    (hR : Rep j T0 P sp O X r m) :
    ∃ r' m', M.run O f (setIn r (lookupCmd (some k))) m =
        PMF.pure (some (r', m', CLook4.LT (lay j T0 P sp) (TwoChoice.hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep j T0 P sp O (unvisited X [some k]) r' m' := by
  classical
  obtain ⟨⟨oP, oI, oF, oGh, oJ, oG⟩, hT, hD⟩ := hR
  have hone : wN w 1 ≠ Word.zero w := fun h => one_ne_zero' hw h
  set L := lay j T0 P sp with hLdef
  set r1 := setIn r (lookupCmd (some k)) with hr1
  have r10 : r1 0 = one w := by simp [r1, setIn, lookupCmd, one]
  have r11 : r1 1 = k := by simp [r1, setIn, lookupCmd]
  have r12 : r1 2 = one w := by simp [r1, setIn, lookupCmd, one]
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → r1 x = r x := by
    intro x hx; simp only [r1, setIn]; rw [dif_neg (by omega)]
  have hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR := by simp only [L, lay]; rw [← hPj]; omega
  have hL2 : L.SCR + 12 ≤ L.S0 := by simp only [L, lay]; omega
  have hnS : CLook4.nS L = sp + 6 := rfl
  have hSL : CLook4.nS L < 2 ^ w := by rw [hnS]; exact hS
  have hP1 : r1 iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : r1 iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : r1 iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have ex := CLook4.lookup_real_exec L hw h4 hSL M hM hjw hH O r1 m r10 r12 hP1 hI1 hF1 hL1 hL2 f
    (by rw [hnS]; omega)
  set B := TwoChoice.hsh j O k with hB
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := CLook4.r0Of_spec L hjw r1 B.1 B.2 r10 hI1 hF1
  set r0 := CLook4.r0Of L r1 B.1 B.2 with hr0
  have hb0 : B.1.val < 2 * P := by rw [hPj]; exact B.1.isLt
  have hb1 : B.2.val < 2 * P := by rw [hPj]; exact B.2.isLt
  have hDj : CLook4.Disj L r0 := CLook4.disj_of L hL1 hL2 r0 (by rw [gB0]; exact B.1.isLt)
    (by rw [gB1]; exact B.2.isLt)
  obtain ⟨-, -, -, hF01, hFiff, hFA, hmem⟩ := CLook4.invC L r0 m hw hSL gP gI gF hDj
    (CLook4.nS L) le_rfl
  set p := CLook4.stC L (r0, m) (CLook4.nS L) with hp
  have hq : ∀ i, CLook4.q L r0 i = CLook4.slotBase L B.1.val B.2.val i := by
    intro i; simp only [CLook4.q, CLook4.base, gB0, gB1]
  set Zs : ℕ → Prop := fun a => ∃ i < CLook4.nS L, a = CLook4.q L r0 i ∧ CLook4.Mi L r0 m i
  have hp2 : p.2 = fun a => if Zs a then Word.zero w else m a := funext hmem
  have hZ : ∀ a, Zs a → ∃ z, z < 3 * (2 * P) + 3 + sp ∧ a = T0 + 4 * z ∧ m a = wN w 1 ∧
      m (a + 1) = k := by
    rintro a ⟨i, hi, rfl, hM1, hM2, -⟩
    obtain ⟨z, hz, he⟩ := slot_z j T0 P sp B.1.val B.2.val i hb0 hb1 (by rw [← hnS]; exact hi)
    refine ⟨z, by omega, by rw [hq, he], hM1, by rw [hM2, g1, r11]⟩
  have hC : ∀ z, z < 3 * (2 * P) + 3 + sp → m (T0 + 4 * z) = wN w 1 →
      m (T0 + 4 * z + 1) = k → Zs (T0 + 4 * z) := by
    intro z hz hfl hk
    obtain ⟨h, hX, hbin⟩ := hT.1 z hz hfl
    rw [hk] at hX
    have e0 : CkGood.bOf j O X ⟨_, h⟩ 0 = B.1.val := by
      simp [CkGood.bOf, hX, CuckooHT.keyOf, B]
    have e1 : CkGood.bOf j O X ⟨_, h⟩ 1 = B.2.val := by
      simp [CkGood.bOf, hX, CuckooHT.keyOf, B]
    rw [e0, e1] at hbin
    obtain ⟨i, hi, he⟩ := slot_cover j T0 P sp B.1.val B.2.val z (by omega) hbin
    refine ⟨i, by rw [hnS]; exact hi, by rw [hq, he], ?_, ?_, by rw [gQ, r12]⟩
    · rw [hq, he]; exact hfl
    · rw [hq, he, g1, r11]; exact hk
  have htab := tab_after T0 (2 * P) sp X (CkGood.bOf j O X) (CkGood.bOf j O (unvisited X [some k]))
    m k Zs hT hZ hC hone (fun i h => bOf_unv j O X _ i h)
  refine ⟨CLook4.finL p.1, p.2, ex, ?_, ⟨?_, by rw [hp2]; exact htab, distinct_unv X hD _⟩⟩
  · -- the answer
    have hfin0 : CLook4.finL p.1 0 = if p.1 iF = one w then one w else Word.zero w := by
      simp [CLook4.finL, iP, iI, iF]
    have hfin1 : CLook4.finL p.1 1 = p.1 iA := by simp [CLook4.finL, iP, iI, iF]
    unfold answer
    rw [hfin0, hfin1]
    by_cases hfound : ∃ i v, X i = some (k, v)
    · obtain ⟨a, ha⟩ := (found_iff T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC).mpr hfound
      obtain ⟨i0, hi0, -, hMi⟩ := ha
      have hF : p.1 iF = one w := hFiff.mpr ⟨i0, hi0, hMi⟩
      obtain ⟨i1, hi1, hM1, hA⟩ := hFA hF
      rw [if_pos hF, if_pos (show one w = Word.ofNat w 1 from rfl), hA]
      simp only [idealAnswer, dif_pos hfound]
      congr 1
      exact value_of T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC hD _
        ⟨i1, hi1, rfl, hM1⟩ _ _ (Classical.choose_spec (Classical.choose_spec hfound))
    · have hF : p.1 iF ≠ one w := by
        intro hF
        obtain ⟨i0, hi0, hMi⟩ := hFiff.mp hF
        exact hfound ((found_iff T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC).mp
          ⟨_, i0, hi0, rfl, hMi⟩)
      rw [if_neg hF, if_neg (fun h => hone (h.symm))]
      simp only [idealAnswer, dif_neg hfound]
  · refine ⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], ?_, ?_, ?_⟩
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inl rfl), r1x _ (by decide)]; exact oGh
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inr (Or.inl rfl)), r1x _ (by decide)]; exact oJ
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inr (Or.inr rfl)), r1x _ (by decide)]; exact oG

theorem lookupNone_spec (j T0 P sp : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : sp + 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w → M.step r = CLook4.lstep (lay j T0 P sp) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : (sp + 6) * 4 + 3 < f)
    (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w)
    (hR : Rep j T0 P sp O X r m) :
    ∃ F : Fin (2 ^ j) × Fin (2 ^ j) → Rg w × Mem w,
      M.run O f (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((F b).1, (F b).2,
          CLook4.LT (lay j T0 P sp) b)) ∧
      ∀ b, answer (F b).1 = none ∧ Rep j T0 P sp O X (F b).1 (F b).2 := by
  classical
  obtain ⟨⟨oP, oI, oF, oGh, oJ, oG⟩, hT, hD⟩ := hR
  have hone : wN w 1 ≠ Word.zero w := fun h => one_ne_zero' hw h
  set r1 := setIn r (lookupCmd none) with hr1
  have r10 : r1 0 = one w := by simp [r1, setIn, lookupCmd, one]
  have r12 : r1 2 = Word.zero w := by simp [r1, setIn, lookupCmd]
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → r1 x = r x := by
    intro x hx; simp only [r1, setIn]; rw [dif_neg (by omega)]
  have hL1 : (lay j T0 P sp).T0 + 12 * 2 ^ (lay j T0 P sp).j ≤ (lay j T0 P sp).SCR := by simp only [lay]; rw [← hPj]; omega
  have hL2 : (lay j T0 P sp).SCR + 12 ≤ (lay j T0 P sp).S0 := by simp only [lay]; omega
  have hnS : CLook4.nS (lay j T0 P sp) = sp + 6 := rfl
  have hSL : CLook4.nS (lay j T0 P sp) < 2 ^ w := by rw [hnS]; exact hS
  have hP1 : r1 iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : r1 iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : r1 iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have ex := CLook4.lookup_none_run (lay j T0 P sp) hw h4 hSL M hM hjw hH O r1 m r10 r12 hP1 hI1 hF1 hL1 hL2 f
    (by rw [hnS]; omega)
  refine ⟨fun B => (CLook4.finL (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1,
    (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).2), ?_, fun B => ?_⟩
  · rw [ex]
    dsimp only [lay]
    congr
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := CLook4.r0Of_spec (lay j T0 P sp) hjw r1 B.1 B.2 r10 hI1 hF1
  have hDj : CLook4.Disj (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2) := CLook4.disj_of (lay j T0 P sp) hL1 hL2 _
    (by rw [gB0]; exact B.1.isLt) (by rw [gB1]; exact B.2.isLt)
  obtain ⟨-, -, -, hF01, hFiff, -, hmem⟩ := CLook4.invC (lay j T0 P sp) _ m hw hSL gP gI gF hDj
    (CLook4.nS (lay j T0 P sp)) le_rfl
  have hnoM : ∀ i, ¬ CLook4.Mi (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2) m i := by
    rintro i ⟨-, -, hQ⟩
    rw [gQ, r12] at hQ; exact hone hQ.symm
  have hF : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 iF ≠ one w := by
    intro h; obtain ⟨i, -, hMi⟩ := hFiff.mp h; exact hnoM i hMi
  have hm2 : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).2 = m := by
    funext a; rw [hmem, if_neg]; rintro ⟨i, -, -, hMi⟩; exact hnoM i hMi
  dsimp only
  rw [hm2]
  refine ⟨?_, ⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF],
    ?_, ?_, ?_⟩, hT, hD⟩
  · have hfin0 : CLook4.finL (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 0 =
        Word.zero w := by
      have hF8 : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 8 ≠ one w := hF
      simp [CLook4.finL, iP, iI, iF, hF8]
    unfold answer; rw [hfin0, if_neg (fun h => hone h.symm)]
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inl rfl), r1x _ (by decide)]; exact oGh
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inr (Or.inl rfl)), r1x _ (by decide)]; exact oJ
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inr (Or.inr rfl)), r1x _ (by decide)]; exact oG

end OblivRAMLib2.CkxLook

end


-- ===== Solutions.OblivRAMLib2.CkxExt =====
section

/-! # OblivRAMLib.CkExt — `Extract` and the register frame of all commands -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxLook

open OblivRAMLib

open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace OblivRAMLib2.CkxMach
open OblivRAMLib2.Embed3

variable {w n : ℕ}

theorem tab_ext (T0 B sp : ℕ) (hT0 : T0 = 3 * n) (hw : 2 * n + 2 ≤ 2 ^ w) (X : Fin n → Elem w)
    (b : Fin n → Fin 2 → ℕ) (m : Mem w) (hT : TabRep T0 B sp X b m) :
    readArr n (OptCompactLib.runD (extC n T0 (3 * B + 3 + sp)) m) = X := by
  obtain ⟨R1, R2, R3⟩ := hT
  have e : ∀ r c, 4 * r + c + T0 = T0 + 4 * r + c := fun r c => by omega
  have e0 : ∀ r, 4 * r + T0 = T0 + 4 * r := fun r => by omega
  apply extC_spec n T0 (3 * B + 3 + sp) hw (by omega) X m
  · intro r hr hf
    rw [e0] at hf
    simp only [e, e0]
    obtain ⟨h, hX, -⟩ := R1 r hr hf
    exact ⟨h, hX⟩
  · intro r r' hr hr' hf hf' he
    rw [e0] at hf hf'
    simp only [e] at he
    exact R2 r r' hr hr' hf hf' he
  · intro i hi
    obtain ⟨z, hz, hf, hidx⟩ := R3 i hi
    exact ⟨z, hz, by rw [e0]; exact hf, by rw [e]; exact hidx⟩

theorem setIn_hi (r : Rg w) (x : Fin 3 → Word w) (i : Fin (960 + 3)) (hi : 3 ≤ i.val) :
    setIn r x i = r i := by simp only [setIn]; rw [dif_neg (by omega)]

/-- `Extract` from any state with zero counters: a fixed trace, then halt. -/
theorem extract_exec (Ly : CLook4.Lay) (d j : ℕ) (cB cE : Circ w) (hw : 5 ≤ w)
    (hdet : cE.Deterministic) (har : OblivCircuit.Circuit.MaxArity cE 8)
    (hlen : cE.length < 2 ^ w * 2 ^ w) (O : Oracle w) (r : Rg w) (m : Mem w) (hR : RegOK r)
    (f : ℕ) (hf : 2 * OblivCircuit.Circuit.cost cE + cE.length + 1 < f) :
    ∃ r', (cM Ly n d j cB cE).run O f (setIn r extractCmd) m =
      PMF.pure (some (cleanup r', OptCompactLib.runD cE m, circTrace cE)) := by
  obtain ⟨-, -, -, oGh, oJ, oG⟩ := hR
  have hw3 : 3 ≤ w := by omega
  set r1 := setIn r (extractCmd (w := w))
  have r10 : r1 0 = two w := by simp [r1, setIn, extractCmd, two]
  have r12 : r1 2 = Word.zero w := by simp [r1, setIn, extractCmd]
  have hsel : ∀ r2 : Rg w, Low r1 r2 →
      (cM Ly n d j cB cE).step r2 = wrapOp r2 ((embed cE).step r2) := by
    intro r2 h2
    apply sel_E Ly n d j cB cE hw3
    · rw [h2 0 (by decide), r10]
    · rw [h2 2 (by decide), r12]; exact zero_ne hw3 2 (by norm_num) (by norm_num)
  have hG : idx r1 = 0 := by
    simp only [idx, r1]; rw [setIn_hi _ _ _ (by decide), setIn_hi _ _ _ (by decide), oGh, oG]
    simp [Word.zero]
  have hJ : (r1 iJ).val = 0 := by simp only [r1]; rw [setIn_hi _ _ _ (by decide), oJ]; rfl
  obtain ⟨r', hex, hh, -, -⟩ := wrap_exec Ly n d j cB cE hw cE r1 hsel hdet har hlen O m hG hJ
  exact ⟨r', hex.run_eq hh f hf⟩

end OblivRAMLib2.CkxLook

end


-- ===== Solutions.OblivRAMLib2.CkxSpecX =====
section

/-! # OblivRAMLib2.CkxSpecX — the large-regime machine `MX` meets `SpecX`

* `tab_extX`: the extract circuit reads back a table at any base `T0 ≥ 3n`.
* `extract_execX`: `Extract` on `cX` (from any `RegOK` state).
* `specX_inst`: `SpecX` for `MX` with `H = hsh j`, `Good = GoodC j s`, stash `StX j (Rof n s)`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
open OblivRAMLib2.CkxMach OblivRAMLib.CkPeel OblivRAMLib.CkPlace OblivRAMLib.CExt OblivRAMLib.CkWin
open OblivRAMLib2.CkShrink OblivRAMLib2.SecX OblivRAMLib2.CkxSpec

variable {w : ℕ}

theorem tab_extX {n : ℕ} (T0 B sp : ℕ) (hT0 : 3 * n ≤ T0) (hw : 2 * n + 2 ≤ 2 ^ w)
    (X : Fin n → Elem w) (b : Fin n → Fin 2 → ℕ) (m : Mem w) (hT : TabRep T0 B sp X b m) :
    readArr n (OptCompactLib.runD (extC n T0 (3 * B + 3 + sp)) m) = X := by
  obtain ⟨R1, R2, R3⟩ := hT
  have e : ∀ r c, 4 * r + c + T0 = T0 + 4 * r + c := fun r c => by omega
  have e0 : ∀ r, 4 * r + T0 = T0 + 4 * r := fun r => by omega
  apply extC_spec n T0 (3 * B + 3 + sp) hw hT0 X m
  · intro r hr hf
    rw [e0] at hf
    simp only [e, e0]
    obtain ⟨h, hX, -⟩ := R1 r hr hf
    exact ⟨h, hX⟩
  · intro r r' hr hr' hf hf' he
    rw [e0] at hf hf'
    simp only [e] at he
    exact R2 r r' hr hr' hf hf' he
  · intro i hi
    obtain ⟨z, hz, hf, hidx⟩ := R3 i hi
    exact ⟨z, hz, by rw [e0]; exact hf, by rw [e]; exact hidx⟩

theorem extract_execX (Ly : CLook4.Lay) (n d j m aC bA : ℕ) (cB1 cB2 cE : Circ w) (hw : 5 ≤ w)
    (hdet : cE.Deterministic) (har : OblivCircuit.Circuit.MaxArity cE 8)
    (hlen : cE.length < 2 ^ w * 2 ^ w) (O : Oracle w) (r : Rg w) (mem : Mem w) (hR : RegOK r)
    (f : ℕ) (hf : 2 * OblivCircuit.Circuit.cost cE + cE.length + 1 < f) :
    ∃ r', (cX Ly n d j m aC bA cB1 cB2 cE).run O f (setIn r extractCmd) mem =
      PMF.pure (some (cleanX r', OptCompactLib.runD cE mem, circTrace cE)) := by
  obtain ⟨-, -, -, oGh, oJ, oG⟩ := hR
  have hw3 : 3 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  set r1 := setIn r (extractCmd (w := w))
  have r10 : r1 0 = two w := by simp [r1, setIn, extractCmd, two]
  have r12 : r1 2 = Word.zero w := by simp [r1, setIn, extractCmd]
  have hsel : ∀ r2 : Rg w, Low r1 r2 →
      (cX Ly n d j m aC bA cB1 cB2 cE).step r2 = wrapG cleanX r2 ((embed cE).step r2) := by
    intro r2 h2
    apply selX_E Ly n d j m aC bA cB1 cB2 cE hw3
    · rw [h2 0 (by decide), r10]
    · rw [h2 2 (by decide), r12]; exact (CLook4.four_ne_zero h4).symm
  have hG : idx r1 = 0 := by
    simp only [idx, r1]; rw [CkxLook.setIn_hi _ _ _ (by decide), CkxLook.setIn_hi _ _ _ (by decide), oGh, oG]
    simp [Word.zero]
  have hJ : (r1 iJ).val = 0 := by simp only [r1]; rw [CkxLook.setIn_hi _ _ _ (by decide), oJ]; rfl
  obtain ⟨r', hex, -, -⟩ := wrapG_exec _ cleanX hw cE r1 hsel hdet har hlen O mem hG hJ
  exact ⟨r', hex.run_eq (selX_H Ly n d j m aC bA cB1 cB2 cE hw3 _ (by simp [cleanX])) f hf⟩

def LyX (n m j P : ℕ) : CLook4.Lay := CkxLook.lay j (3 * n + 3 * m) P 0
noncomputable def cEX (n m P : ℕ) : Circ w := extC n (3 * n + 3 * m) (3 * (2 * P) + 3 + 0)

/-- The large-regime hash-table machine. -/
noncomputable def MX (n s j P m : ℕ) : Machine w 960 :=
  cX (LyX n m j P) n (dX n m P) j m (aCX n m P) (bAX n m P) (cB1X n P s m) (cB2X n P m) (cEX n m P)

theorem specX_inst (n s j P m fuel : ℕ) (hw5 : 5 ≤ w) (hw1 : 4 * n + 8 ≤ 2 ^ w)
    (hw2 : 2 * P + 8 ≤ 2 ^ w) (hP : 0 < P) (hPj : 2 * P = 2 ^ j) (hjw : j ≤ w)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hms : min (4 * (s + 1)) n ≤ m)
    (hlen1 : (cB1X (w := w) n P s m).length < 2 ^ w * 2 ^ w)
    (hlen2 : (cB2X (w := w) n P m).length < 2 ^ w * 2 ^ w)
    (hlenE : (cEX (w := w) n m P).length < 2 ^ w * 2 ^ w)
    (hF : FX (w := w) n P s m ≤ fuel) (hfL : (0 + 6) * 4 + 4 < fuel)
    (hfE : 2 * OblivCircuit.Circuit.cost (cEX (w := w) n m P) + (cEX (w := w) n m P).length + 1 < fuel) :
    SpecX (MX (w := w) n s j P m) fuel j m (fun O k => TwoChoice.hsh j O k)
      (fun O (X : Fin n → Elem w) r mem => CkxLook.Rep j (3 * n + 3 * m) P 0 O X r mem)
      (CuckooHT.GoodC (n := n) j s) (fun O (I : Fin n → Elem w) => StX j (Rof n s) O I) (tbX (w := w) n P s m) (circTrace (cEX (w := w) n m P))
      (CLook4.LT (LyX n m j P)) := by
  have hw3 : 3 ≤ w := by omega
  have hw2' : 2 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw5)
  have hS : 0 + 6 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw5)
  have hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w →
      (MX (w := w) n s j P m).step r = CLook4.lstep (CkxLook.lay j (3 * n + 3 * m) P 0) r :=
    fun r h0 h2 h2' => selX_L _ _ _ _ _ _ _ _ _ _ hw3 r h0 h2 h2'
  have hH : ∀ r : Rg w, r 2 = CLook4.four w → (MX (w := w) n s j P m).step r = .halt :=
    fun r h2 => selX_H _ _ _ _ _ _ _ _ _ _ hw3 r h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O I _ hG
    have hdef := CkGood.goodC_defic j s O I hG
    have hst1 : ∀ F : Finset (Fin n), (∀ i ∈ F, st0X I i = 1) →
        F.card ≤ (binsOf (CkGood.bOf j O I) F).card + s :=
      fun F hF => hdef F (fun i hi h => by have := hF i hi; simp [st0X, h] at this)
    refine ⟨(nAct_Rof _ s _ hst1).trans hms, fun i hi => ?_⟩
    simp only [StX, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := iter_active _ _ _ _ hi
    unfold st0X at this; split_ifs at this with h; exact h
  · intro O I π hI hG
    exact build_X (LyX n m j P) (cEX n m P) n s j P m hw5 hw1 hw2 hP hPj hm1 hmn hms hlen1 hlen2
      fuel hF O I π hI hG
  · intro O X r mem k c hc hR
    rcases hc with rfl | rfl
    · exact CkxLook.lookup_spec j (3 * n + 3 * m) P 0 hw2' h4 hS hjw hPj _ hM hH fuel (by omega)
        O X r mem k hR
    · obtain ⟨r', m', h1, h2, h3⟩ := CkxLook.lookup_spec j (3 * n + 3 * m) P 0 hw2' h4 hS hjw hPj _
        hM hH (fuel - 1) (by omega) O X r mem k hR
      refine ⟨r', m', ?_, h2, h3⟩
      have hs : (MX (w := w) n s j P m).step (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          .sample 1 Nat.one_pos (fun _ => normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2])) :=
        selX_N _ _ _ _ _ _ _ _ _ _ hw3 _ (by simp [setIn, one]) (by simp [setIn, two]) h4
      have hn : normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) = setIn r (lookupCmd (some k)) := by
        funext i
        by_cases hi : i = 2
        · subst hi; simp [normL, setIn, lookupCmd, one]
        · simp only [normL, Function.update_of_ne hi, setIn]
          split_ifs with h
          · have hv : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
            rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with e | e
            · rw [show (⟨i, h⟩ : Fin 3) = 0 from Fin.ext e]; rfl
            · rw [show (⟨i, h⟩ : Fin 3) = 1 from Fin.ext e]; rfl
          · rfl
      rw [show fuel = (fuel - 1) + 1 by omega, Machine.run_succ_skip _ _ _ _ _ hs, hn]
      exact h1
  · intro O X r mem hR
    exact CkxLook.lookupNone_spec j (3 * n + 3 * m) P 0 hw2' h4 hS hjw hPj _ hM hH fuel (by omega)
      O X r mem hR
  · intro O X r mem hR
    obtain ⟨r', he⟩ := extract_execX (LyX n m j P) n (dX n m P) j m (aCX n m P) (bAX n m P)
      (cB1X n P s m) (cB2X n P m) (cEX n m P) hw5 (det_extC _ _ _) (arity_extC _ _ _) hlenE O r mem
      hR.1 fuel hfE
    exact ⟨_, _, he, tab_extX (3 * n + 3 * m) (2 * P) 0 (by omega) (by omega) X _ mem hR.2.1⟩

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkxCostX =====
section

/-! # OblivRAMLib2.CkxCostX — `HTCostX` from a fixed Build trace, fixed-length lookups, a fixed
Extract trace and an address bound on all of them -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivHT2 OblivRAMLib

variable {w n : ℕ}

/-- The lookup commands of the experiment with `m₂ = 0`. -/
def LCmd (x : Fin 3 → Word w) : Prop :=
  x = lookupCmd none ∨ ∃ k c, (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) ∧ x = ![Word.ofNat w 1, k, c]

theorem lcmd_of {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (q : Option (Word w)) :
    LCmd (lookupCmdX S₁ S₂ q) := by
  cases q with
  | none => exact Or.inl rfl
  | some k =>
    obtain ⟨c, hc, h⟩ := SecX.lookupCmdX_some S₁ S₂ k
    exact Or.inr ⟨k, c, hc, h⟩

theorem lookupsX_support {m₁ : ℕ} (M : Machine w 960) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (Lt Sp : ℕ)
    (Inv : Regs w 960 → Prop)
    (hL : ∀ r m x, LCmd x → Inv r → ∀ y ∈ (M.run O fuel (setIn r x) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length = Lt ∧ ∀ e ∈ t, e.2 < Sp) :
    ∀ T r m h, Inv r → ∀ y ∈ (realLookupsX M fuel O a S₁ S₂ T r m h).support,
      y = none ∨ ∃ r' m' L, y = some (r', m', h ++ L) ∧ Inv r' ∧
        ∀ p ∈ L, p.2.length = Lt ∧ ∀ e ∈ p.2, e.2 < Sp := by
  intro T
  induction T with
  | zero =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inr ⟨r, m, [], by simp [hy], hr, by simp⟩
  | succ T ih =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨r1, m1, t1, rfl, hr1, ht1, hs1⟩ := hL r m _ (lcmd_of S₁ S₂ _) hr z hz
    rcases ih r1 m1 _ hr1 y hy with h0 | ⟨r', m', L, rfl, hr', hLt⟩
    · exact Or.inl h0
    · refine Or.inr ⟨r', m', (combAnswer S₁ S₂ (a.next h) (answer r1), t1) :: L, by simp, hr', ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨ht1, hs1⟩
      · exact hLt p hp

theorem htcostX_of {m₁ : ℕ} (M : Machine w 960) (fuel : ℕ) (tb te : Trace) (Lt Sp : ℕ)
    (Inv : Regs w 960 → Prop)
    (hB : ∀ (O : Oracle w) (m : Mem w),
      ∀ y ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) m).support,
        ∃ r m', y = some (r, m', tb) ∧ Inv r)
    (hL : ∀ O r m x, LCmd x → Inv r → ∀ y ∈ (M.run O fuel (setIn r x) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length = Lt ∧ ∀ e ∈ t, e.2 < Sp)
    (hE : ∀ (O : Oracle w) r m, Inv r → ∃ r' m',
      M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)))
    (hSb : ∀ e ∈ tb, e.2 < Sp) (hSe : ∀ e ∈ te, e.2 < Sp) :
    HTCostX n m₁ 0 M fuel tb.length Lt te.length Sp := by
  intro O a T π x hx
  simp only [realWithX, PMF.mem_support_bind_iff] at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain ⟨r1, m1, rfl, hr1⟩ := hB O _ y1 hy1
  simp only [PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rcases lookupsX_support M fuel O a _ _ Lt Sp Inv (fun r m x hx hr => hL O r m x hx hr) T r1 m1 []
    hr1 y hy with rfl | ⟨r2, m2, L, rfl, hr2, hLt⟩
  · simp at hx
  · obtain ⟨r3, m3, he⟩ := hE O r2 m2 hr2
    simp only [he, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [Option.some.injEq] at hx
    subst hx
    try simp only [List.nil_append] at hLt
    refine ⟨le_rfl, fun p hp => ?_, le_rfl, ?_⟩
    · rw [(hLt p (by simpa using hp)).1]
    · intro e he'
      simp only [List.nil_append, List.mem_append, List.mem_flatMap] at he'
      rcases he' with (h | ⟨p, hp, h⟩) | h
      · exact hSb e h
      · exact (hLt p hp).2 e h
      · exact hSe e h

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkxLCost =====
section

/-! # OblivRAMLib2.CkxLCost — every lookup of `MX` has the fixed trace length `24`, keeps
`RegOK`, and touches only addresses below the stash scratch area -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
open OblivRAMLib2.CkxSpec

variable {w : ℕ}

theorem LT_lengthX (L : CLook4.Lay) (b : Fin (2 ^ L.j) × Fin (2 ^ L.j)) :
    (CLook4.LT L b).length = CLook4.nS L * 4 := by
  simp [CLook4.LT, CLook4.slotTrace, List.length_flatMap]

theorem LT_addrX (j T0 P : ℕ) (hPj : 2 * P = 2 ^ j)
    (b : Fin (2 ^ j) × Fin (2 ^ j)) :
    ∀ e ∈ CLook4.LT (CkxLook.lay j T0 P 0) b, e.2 < T0 + 4 * (6 * P + 3) := by
  intro e he
  simp only [CLook4.LT, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, hi, he⟩ := he
  obtain ⟨z, hz, hq⟩ := CkxLook.slot_z j T0 P 0 b.1.val b.2.val i (by rw [hPj]; exact b.1.isLt)
    (by rw [hPj]; exact b.2.isLt) hi
  simp only [CLook4.slotTrace, hq, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem regOK_finX (L : CLook4.Lay) (r : Rg w) (m : Mem w) (B0 B1 : Fin (2 ^ L.j)) (J : ℕ)
    (h1 : r iGh = Word.zero w) (h2 : r iJ = Word.zero w) (h3 : r iG = Word.zero w) :
    RegOK (CLook4.finL (CLook4.stC L (CLook4.r0Of L r B0 B1, m) J).1) := by
  refine ⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF],
    by simp [CLook4.finL, iP, iI, iF], ?_, ?_, ?_⟩
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inl rfl)]; exact h1
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inr (Or.inl rfl))]; exact h2
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inr (Or.inr rfl))]; exact h3

/-- Lookup cost for a published command `lookupCmd kq`, for any machine running `lstep`. -/
theorem lookup_costX0 (j T0 P : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (h6 : 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w →
      M.step r = CLook4.lstep (CkxLook.lay j T0 P 0) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : 27 < f)
    (O : Oracle w) (r : Rg w) (m : Mem w) (kq : Option (Word w)) (hR : RegOK r) :
    ∀ y ∈ (M.run O f (setIn r (lookupCmd kq)) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ RegOK r' ∧ t.length = 24 ∧
        ∀ e ∈ t, e.2 < T0 + 4 * (6 * P + 3) := by
  obtain ⟨oP, oI, oF, oGh, oJ, oG⟩ := hR
  set L := CkxLook.lay j T0 P 0 with hLdef
  have hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR := by simp only [L, CkxLook.lay]; rw [← hPj]; omega
  have hL2 : L.SCR + 12 ≤ L.S0 := by simp only [L, CkxLook.lay]; omega
  have hSL : CLook4.nS L < 2 ^ w := by
    show 0 + 6 < 2 ^ w; omega
  have hnS : CLook4.nS L * 4 = 24 := rfl
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
    intro x hx; simp only [setIn]; rw [dif_neg (by omega)]
  have hP1 : setIn r (lookupCmd kq) iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : setIn r (lookupCmd kq) iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : setIn r (lookupCmd kq) iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have hG1 := r1x iGh (by decide); have hJ1 := r1x iJ (by decide); have hG3 := r1x iG (by decide)
  have h0 : setIn r (lookupCmd kq) 0 = one w := by
    cases kq <;> simp [setIn, lookupCmd, one]
  intro y hy
  cases kq with
  | none =>
    have h2 : setIn r (lookupCmd (none : Option (Word w))) 2 = Word.zero w := by
      simp [setIn, lookupCmd]
    rw [CLook4.lookup_none_run L hw h4 hSL M hM hjw hH O _ m h0 h2 hP1 hI1 hF1 hL1 hL2
      f (by rw [hnS]; omega)] at hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨B, -, rfl⟩ := hy
    exact ⟨_, _, _, rfl, regOK_finX _ _ m _ _ _ (hG1.trans oGh) (hJ1.trans oJ) (hG3.trans oG),
      by rw [LT_lengthX]; rfl, LT_addrX j T0 P hPj B⟩
  | some k =>
    have h2 : setIn r (lookupCmd (some k)) 2 = one w := by simp [setIn, lookupCmd, one]
    rw [CLook4.lookup_real_exec L hw h4 hSL M hM hjw hH O _ m h0 h2 hP1 hI1 hF1 hL1
      hL2 f (by rw [hnS]; omega), PMF.support_pure, Set.mem_singleton_iff] at hy
    exact ⟨_, _, _, hy, regOK_finX _ _ m _ _ _ (hG1.trans oGh) (hJ1.trans oJ) (hG3.trans oG),
      by rw [LT_lengthX]; rfl, LT_addrX j T0 P hPj _⟩

/-- The `hL` hypothesis of `htcostX_of` for `MX`. -/
theorem lookup_costMX (n s j P m : ℕ) (hw5 : 5 ≤ w) (hjw : j ≤ w) (hPj : 2 * P = 2 ^ j)
    (f : ℕ) (hf : 28 < f) (O : Oracle w) (r : Rg w) (mem : Mem w) (x : Fin 3 → Word w)
    (hx : LCmd x) (hR : RegOK r) :
    ∀ y ∈ ((MX (w := w) n s j P m).run O f (setIn r x) mem).support,
      ∃ r' m' t, y = some (r', m', t) ∧ RegOK r' ∧ t.length = 24 ∧
        ∀ e ∈ t, e.2 < 3 * n + 3 * m + 4 * (6 * P + 3) := by
  have hw3 : 3 ≤ w := by omega
  have hw2' : 2 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw5)
  have hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w →
      (MX (w := w) n s j P m).step r = CLook4.lstep (CkxLook.lay j (3 * n + 3 * m) P 0) r :=
    fun r h0 h2 h2' => selX_L _ _ _ _ _ _ _ _ _ _ hw3 r h0 h2 h2'
  have hH : ∀ r : Rg w, r 2 = CLook4.four w → (MX (w := w) n s j P m).step r = .halt :=
    fun r h2 => selX_H _ _ _ _ _ _ _ _ _ _ hw3 r h2
  have base := lookup_costX0 j (3 * n + 3 * m) P hw2' h4
    (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw5)) hjw hPj _ hM hH
  rcases hx with rfl | ⟨k, c, hc, rfl⟩
  · exact base f (by omega) O r mem none hR
  · rcases hc with rfl | rfl
    · exact base f (by omega) O r mem (some k) hR
    · have hs : (MX (w := w) n s j P m).step (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          .sample 1 Nat.one_pos (fun _ => normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2])) :=
        selX_N _ _ _ _ _ _ _ _ _ _ hw3 _ (by simp [setIn, one]) (by simp [setIn, two]) h4
      have hn : normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) = setIn r (lookupCmd (some k)) := by
        funext i
        by_cases hi : i = 2
        · subst hi; simp [normL, setIn, lookupCmd, one]
        · simp only [normL, Function.update_of_ne hi, setIn]
          split_ifs with h
          · have hv : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
            rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with e | e
            · rw [show (⟨i, h⟩ : Fin 3) = 0 from Fin.ext e]; rfl
            · rw [show (⟨i, h⟩ : Fin 3) = 1 from Fin.ext e]; rfl
          · rfl
      rw [show f = (f - 1) + 1 by omega, Machine.run_succ_skip _ _ _ _ _ hs, hn]
      exact base (f - 1) (by omega) O r mem (some k) hR

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.CkxAddr =====
section

/-! # OblivRAMLib2.CkxAddr — address bounds of the large-regime circuits

`AddrLt c B`: every gate of `c` touches only cells `< B`; then every entry of `circTrace c` has
address `< B`. Bounds for the primitives (cells, passes, record sorters) and for the build and
extract circuits of `MX`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkShrink

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel OblivRAMLib.CkPlace OblivRAMLib.CkBuild
open OblivRAMLib.CkRoute OblivRAMLib.CkStash OblivRAMLib.CkRank

def AddrLt {W : Type} (c : Circuit W) (B : ℕ) : Prop := ∀ g ∈ c, ∀ i, g.addr i < B

section gen

variable {W : Type}

theorem addr_nil (B : ℕ) : AddrLt ([] : Circuit W) B := fun g hg => by simp at hg

theorem addr_mono {c : Circuit W} {B B' : ℕ} (h : AddrLt c B) (hB : B ≤ B') : AddrLt c B' :=
  fun g hg i => lt_of_lt_of_le (h g hg i) hB

theorem addr_append {c₁ c₂ : Circuit W} {B : ℕ} (h₁ : AddrLt c₁ B) (h₂ : AddrLt c₂ B) :
    AddrLt (c₁ ++ c₂) B := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem addr_seqC (cs : List (Circuit W)) {B : ℕ} (h : ∀ c ∈ cs, AddrLt c B) :
    AddrLt (seqC cs) B := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg

theorem addr_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {B : ℕ}
    (h : ∀ a ∈ L, a < B) : AddrLt (opC L hL G) B := by
  intro g hg i; simp [opC] at hg; subst hg
  exact h _ (List.get_mem L i)

theorem addr_cellC [Inhabited W] (g : CG W) {B : ℕ} (h1 : g.t < B) (h2 : ∀ a ∈ g.src, a < B) :
    AddrLt (cellC g) B := by
  unfold cellC; apply addr_opC
  intro a ha
  rcases List.mem_cons.1 (List.mem_dedup.1 ha) with rfl | ha
  · exact h1
  · exact h2 a ha

theorem addr_passC [Inhabited W] (gs : List (CG W)) {B : ℕ}
    (h : ∀ g ∈ gs, g.t < B ∧ ∀ a ∈ g.src, a < B) : AddrLt (passC gs) B := by
  unfold passC; apply addr_seqC; intro c hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  exact addr_cellC g (h g hg).1 (h g hg).2

theorem addr_shiftC (c : Circuit W) (d : ℕ) {B : ℕ} (h : AddrLt c B) :
    AddrLt (OptShuffleAux.shiftC c d) (B + d) := by
  intro g hg i
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := h g' hg' i
  simp only [OptShuffleAux.shiftGate]; omega

end gen

variable {w : ℕ}

theorem addr_wpass (d j N : ℕ) (src : ℕ → List ℕ) (φ : ℕ → Word w → List (Word w) → Word w)
    {B : ℕ} (h : ∀ p < N, cl d p j < B ∧ ∀ a ∈ src p, a < B) : AddrLt (wpass d j N src φ) B := by
  unfold wpass; apply addr_passC
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  exact h p (List.mem_range.1 hp)

theorem mul_add_lt {s i j N : ℕ} (hi : i < N) (hj : j < s) : s * i + j < s * N :=
  calc s * i + j < s * i + s := by omega
    _ = s * (i + 1) := by ring
    _ ≤ s * N := Nat.mul_le_mul_left _ hi

theorem addr_netC (s : ℕ) (key : Word w → ℕ) {N : ℕ} (cs : List (Comparator N)) :
    AddrLt (netC (w := w) s key cs) (s * N) := by
  unfold netC; apply addr_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply addr_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs with hh
  · unfold cswapC; apply addr_opC
    have hi := c.i.isLt; have hk := c.j.isLt
    have a1 := mul_add_lt (s := s) hi hh.2; have a2 := mul_add_lt (s := s) hk hh.2
    have a3 := mul_add_lt (s := s) (j := 0) hi (by omega)
    have a4 := mul_add_lt (s := s) (j := 0) hk (by omega)
    intro a ha; unfold cellsJ at ha; split_ifs at ha <;> simp at ha <;> omega
  · exact addr_nil _

theorem addr_sortR (d N : ℕ) : AddrLt (sortR (w := w) d N) (16 * N + d) :=
  addr_shiftC _ d (addr_netC _ _ _)

theorem addr_sortC (d N : ℕ) : AddrLt (sortC (w := w) d N) (4 * N + d) :=
  addr_shiftC _ d (addr_netC _ _ _)

theorem trace_addr (c : Embed3.Circ w) {B : ℕ} (h : AddrLt c B) :
    ∀ e ∈ Embed3.circTrace c, e.2 < B := by
  intro e he
  simp only [Embed3.circTrace, List.mem_flatMap, Embed3.gateTrace, List.mem_append,
    List.mem_map, List.mem_range] at he
  obtain ⟨g, hg, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)⟩ := he <;>
  · simp only [Embed3.addrN, dif_pos hi]; exact h g hg _


/-! ### The build and extract circuits -/


theorem addr_initC (d n U : ℕ) (h : d + 32 * n ≤ U) : AddrLt (initC (w := w) d n) U := by
  unfold initC
  refine addr_append (addr_append (addr_append (addr_append ?_ ?_) ?_) ?_) ?_ <;>
    apply addr_wpass <;> (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)

theorem addr_levC (d M B U : ℕ) (h : d + 16 * (2 * M + 3) ≤ U) : AddrLt (levC (w := w) d M B) U := by
  unfold levC p1C p2C p3C p4C
  refine addr_append (addr_append (addr_append (addr_append (addr_append ?_ ?_) ?_) ?_) ?_) ?_
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · exact addr_mono (addr_sortR _ _) (by omega)
  · apply addr_wpass; intro p hp; refine ⟨by unfold cl; omega, ?_⟩; intro a ha
    simp only [winSrc, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha; unfold cl; omega
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · exact addr_mono (addr_sortR _ _) (by omega)
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)

theorem addr_roundC (d n B M U : ℕ) (h : d + 16 * (2 * M + 3) ≤ U) :
    AddrLt (roundC (w := w) d n B M) U := by
  unfold roundC idxC cmpC
  refine addr_append (addr_append (addr_append ?_ (addr_levC d M B U h)) ?_) ?_
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · exact addr_mono (addr_sortR _ _) (by omega)

theorem addr_roundsC (d n B s U : ℕ) (h : d + 16 * (2 * n + 3) ≤ U) :
    ∀ R, AddrLt (roundsC (w := w) d n B s R) U
  | 0 => addr_nil _
  | R + 1 => addr_append (addr_roundsC d n B s U h R)
      (addr_roundC _ _ _ _ _ (by have : Mof n s R ≤ n := min_le_left _ _; omega))

theorem addr_peelC (d n B s R M a U : ℕ) (h : d + 16 * (2 * n + 3) ≤ U) (hM : M ≤ n)
    (ha : a < U) : AddrLt (peelC (w := w) d n B s R M a) U := by
  unfold peelC w9C cmpAllC cntC cmpC accC
  refine addr_append (addr_append (addr_append ?_ (addr_roundsC d n B s U h R))
    (addr_append ?_ ?_)) ?_
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · exact addr_mono (addr_sortR _ _) (by omega)
  · apply addr_passC; intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have := List.mem_range.1 hj
    refine ⟨ha, ?_⟩; intro x hx; simp [accG, cl] at hx; omega

theorem addr_b1C (d n P s R m a U : ℕ) (h : d + 16 * (2 * n + 3) ≤ U) (hm : m ≤ n) (ha : a < U) :
    AddrLt (b1C (w := w) d n P s R m a) U :=
  addr_append (addr_initC d n U (by omega)) (addr_peelC _ _ _ _ _ _ _ _ h hm ha)

theorem addr_exportC (d dS m base U : ℕ) (h1 : dS + 17 * m ≤ U) (h2 : d + 32 * m ≤ U)
    (h3 : base + 3 * m ≤ U) : AddrLt (exportC (w := w) d dS m base) U := by
  unfold exportC
  refine addr_append (addr_append (addr_append (addr_append (addr_append (addr_append
    (addr_append (addr_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact addr_mono (addr_sortR _ _) (by omega)
    | (apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega))
    | skip
  apply addr_passC; intro g hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
  have := List.mem_range.1 hr
  refine ⟨by simp only [OblivRAMLib2.CkShrink.stG]; omega, ?_⟩
  intro x hx; simp [OblivRAMLib2.CkShrink.stG, cl] at hx; omega

theorem addr_finC (d n U : ℕ) (h : d + 32 * n ≤ U) : AddrLt (finC (w := w) d n) U := by
  unfold finC fkC idxC
  refine addr_append (addr_append ?_ (addr_mono (addr_sortR _ _) (by omega))) ?_ <;>
    apply addr_wpass <;> (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)

theorem addr_routeC (d N1 P : ℕ) (κ : List (Word w) → Word w) (outT : ℕ → ℕ) (U : ℕ)
    (h : d + 16 * N1 ≤ U) (hP : P ≤ N1) (hout : ∀ b < P, outT b + 3 < U) :
    AddrLt (routeC d N1 P κ outT) U := by
  unfold routeC keyC markC applyC outC
  refine addr_append (addr_append (addr_append (addr_append (addr_append ?_ ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact addr_mono (addr_sortR _ _) (by omega)
    | (apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega))
    | skip
  apply addr_passC; intro g hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
  have := List.mem_range.1 hr
  have h4 := hout (r / 4) (by omega)
  refine ⟨by simp only [OblivRAMLib.CkRoute.outG]; omega, ?_⟩
  intro x hx; simp [OblivRAMLib.CkRoute.outG, cl] at hx; split_ifs at hx <;> omega

theorem addr_stC (d n sp S0 U : ℕ) (h1 : d + 32 * n ≤ U) (h2 : S0 + 4 * sp ≤ U)
    (h3 : d + 16 * sp ≤ U) : AddrLt (stC (w := w) d n sp S0) U := by
  unfold stC st1C st3C
  refine addr_append (addr_append ?_ (addr_mono (addr_sortR _ _) (by omega))) ?_
  · apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)
  · apply addr_passC; intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    have := List.mem_range.1 hr
    refine ⟨by simp only [OblivRAMLib.CkStash.stG]; omega, ?_⟩
    intro x hx; simp [OblivRAMLib.CkStash.stG, cl] at hx; split_ifs at hx <;> omega

theorem addr_rkC (d n B U : ℕ) (h : d + 32 * n ≤ U) : AddrLt (rkC (w := w) d n B) U := by
  unfold rkC rk1C rk3C
  refine addr_append (addr_append ?_ (addr_mono (addr_sortR _ _) (by omega))) ?_ <;>
    apply addr_wpass <;> (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)

theorem addr_rtC (d n P T0 h r U : ℕ) (hh : h ≤ 1) (hr : r ≤ 2) (h1 : d + 16 * (2 * n + P) ≤ U)
    (h2 : T0 + 4 * (6 * P + 3) ≤ U) : AddrLt (rtC (w := w) d n P T0 h r) U := by
  unfold rtC
  apply addr_routeC _ _ _ _ _ _ h1 (by omega)
  intro b hb
  have hP : h * P ≤ P := by rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> simp
  unfold outT
  generalize h * P = x at hP ⊢
  omega

theorem addr_placeC (d n P sp T0 U : ℕ) (h1 : d + 16 * (2 * n + P) ≤ U)
    (h2 : T0 + 4 * (6 * P + 3) + 4 * sp ≤ U) (h3 : d + 16 * sp ≤ U) :
    AddrLt (placeC (w := w) d n P sp T0) U := by
  unfold placeC phC
  have hr := fun h r (hh : h ≤ 1) (hr : r ≤ 2) => addr_rtC (w := w) d n P T0 h r U hh hr h1 (by omega)
  refine addr_append (addr_append (addr_append (addr_append (addr_append (addr_append
    (addr_append (addr_append (addr_stC d n sp _ U (by omega) (by omega) h3)
    (addr_rkC d n _ U (by omega))) (addr_append ?_ ?_)) (hr 0 0 (by norm_num) (by norm_num)))
    (hr 0 1 (by norm_num) (by norm_num))) (hr 0 2 (by norm_num) (by norm_num)))
    (hr 1 0 (by norm_num) (by norm_num))) (hr 1 1 (by norm_num) (by norm_num)))
    (hr 1 2 (by norm_num) (by norm_num))
  all_goals (apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega))

theorem addr_tailC (d n P T0 U : ℕ) (h1 : d + 16 * (2 * n + P) ≤ U)
    (h2 : T0 + 4 * (6 * P + 3) ≤ U) : AddrLt (tailC (w := w) d n P T0) U := by
  unfold tailC deacC
  refine addr_append (addr_append ?_ (addr_finC d n U (by omega)))
    (addr_placeC d n P 0 T0 U h1 (by omega) (by omega))
  apply addr_wpass; (intro p hp; refine ⟨(by unfold cl; omega), ?_⟩; intro a ha; simp [cl] at ha <;> omega)

theorem addr_b2C (d n P m U : ℕ) (h1 : d + 16 * (2 * n + P) + 17 * m ≤ U) (hm : m ≤ n)
    (h2 : 3 * n + 3 * m + 4 * (6 * P + 3) ≤ U) : AddrLt (b2C (w := w) d n P m) U := by
  unfold b2C
  exact addr_append (addr_exportC _ _ _ _ U (by omega) (by omega) (by omega))
    (addr_tailC _ _ _ _ U (by omega) (by omega))

theorem addr_extC (n d M0 U : ℕ) (h1 : d + 4 * (M0 + n) ≤ U) (h2 : 3 * n ≤ U) :
    AddrLt (extC (w := w) n d M0) U := by
  unfold extC
  refine addr_append (addr_append (addr_append (addr_append (addr_append ?_ ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact addr_mono (addr_sortC _ _) (by omega)
    | skip
  all_goals
    apply addr_passC; intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    have := List.mem_range.1 hr
    refine ⟨by simp only [keyG, markG, applyG, OblivRAMLib.CExt.outG]; omega, ?_⟩
    intro x hx; simp [keyG, markG, applyG, OblivRAMLib.CExt.outG] at hx; omega

end OblivRAMLib2.CkShrink

end


-- ===== Solutions.OblivRAMLib2.CkxCostB =====
section

/-! # OblivRAMLib2.CkxCostB — costs, gate-count and address bounds of the large-regime circuits -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxM

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt OblivRAMLib.CkSort OblivRAMLib.CkWin
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel OblivRAMLib.CkPlace OblivRAMLib.CkBuild
open OblivRAMLib.CkPos OblivRAMLib2.CkShrink OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach

variable {w : ℕ}

/-! ### Gates have positive arity -/

theorem pos_roundsC (d n B s : ℕ) : ∀ R, PosAr (roundsC (w := w) d n B s R)
  | 0 => pos_nil
  | R + 1 => pos_append (pos_roundsC d n B s R) (by
      unfold roundC idxC cmpC
      exact pos_append (pos_append (pos_append (pos_wpass _ _ _ _ _) (pos_levC _ _ _))
        (pos_wpass _ _ _ _ _)) (pos_sortR _ _))

theorem pos_cB1X (n P s m : ℕ) : PosAr (cB1X (w := w) n P s m) := by
  unfold cB1X b1C peelC w9C cmpAllC cntC accC cmpC
  exact pos_append (pos_initC _ _) (pos_append (pos_append (pos_append (pos_wpass _ _ _ _ _)
    (pos_roundsC _ _ _ _ _)) (pos_append (pos_wpass _ _ _ _ _) (pos_sortR _ _))) (pos_passC _))

theorem pos_cB2X (n P m : ℕ) : PosAr (cB2X (w := w) n P m) := by
  unfold cB2X b2C exportC tailC deacC finC fkC idxC
  refine pos_append ?_ (pos_append (pos_append (pos_wpass _ _ _ _ _)
    (pos_append (pos_append (pos_wpass _ _ _ _ _) (pos_sortR _ _)) (pos_wpass _ _ _ _ _)))
    (pos_placeC _ _ _ _ _))
  repeat' first | apply pos_append | apply pos_wpass | apply pos_sortR | apply pos_passC

/-! ### Costs -/

theorem cost_cB1X (n P s m C : ℕ) (hC : 1 ≤ C) (hc2 : Nat.clog 2 (2 * n) ≤ C) (hm : m ≤ n) :
    (cB1X (w := w) n P s m).cost ≤ 2 ^ 240 * (n * C) := by
  have h1 := cost_initC (w := w) (dX n m P) n
  have h2 := cost_peelC (w := w) (dX n m P) n (2 * P) s (Rof n s) m (aCX n m P)
  have hsR := s_Rof_le n s
  unfold cB1X b1C; rw [cost_append]
  set A := 10 ^ 66
  set X := Nat.clog 2 (2 * n)
  set R := Rof n s
  have e0 : 2 * (2 * n + 2 * s * R) ≤ 8 * n := by
    have : 2 * s * R = 2 * (s * R) := by ring
    omega
  have e1 : (3 * A * X + 64) * (2 * (2 * n + 2 * s * R)) ≤ (3 * A * C + 64) * (8 * n) :=
    Nat.mul_le_mul (by have := Nat.mul_le_mul_left (3 * A) hc2; omega) e0
  have e2 : A * (2 * n) * X ≤ A * (2 * n) * C := Nat.mul_le_mul_left _ hc2
  have hnC : n ≤ n * C := Nat.le_mul_of_pos_right n hC
  have hA : 26 * A + 700 ≤ 2 ^ 240 := by simp only [A]; norm_num
  have t5 : (26 * A + 700) * (n * C) ≤ 2 ^ 240 * (n * C) := Nat.mul_le_mul_right _ hA
  nlinarith

theorem cost_cB2X (n P m C : ℕ) (hC : 1 ≤ C) (hc2 : Nat.clog 2 (2 * n) ≤ C)
    (hc5 : Nat.clog 2 (2 * n + P) ≤ 5 * C) (hP : P ≤ 16 * n) (hm : m ≤ n) :
    (cB2X (w := w) n P m).cost ≤ 2 ^ 240 * (n * C) := by
  have h1 := cost_exportC (w := w) (dX n m P) (dX n m P + 16 * (2 * n + P)) m (3 * n)
  have h2 := cost_tailC (w := w) (dX n m P) n P (3 * n + 3 * m)
  unfold cB2X b2C; rw [cost_append]
  set A := 10 ^ 66
  have hcm : Nat.clog 2 m ≤ C := (Nat.clog_mono_right 2 (by omega : m ≤ 2 * n)).trans hc2
  have e1 : A * m * Nat.clog 2 m ≤ A * n * C := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hcm
  have e2 : A * (2 * n) * Nat.clog 2 (2 * n) ≤ A * (2 * n) * C := Nat.mul_le_mul_left _ hc2
  have e3 : A * (2 * n + P) * Nat.clog 2 (2 * n + P) ≤ A * (18 * n) * (5 * C) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc5
  have hnC : n ≤ n * C := Nat.le_mul_of_pos_right n hC
  have hA : 1300 * A + 5000 ≤ 2 ^ 240 := by simp only [A]; norm_num
  have t5 : (1300 * A + 5000) * (n * C) ≤ 2 ^ 240 * (n * C) := Nat.mul_le_mul_right _ hA
  nlinarith

theorem cost_cEX (n m P C : ℕ) (hC : 1 ≤ C) (hn : 1 ≤ n) (hP : 2 * P ≤ 32 * n)
    (hcl : Nat.clog 2 (3 * (2 * P) + 3 + 0 + n) ≤ 7 * C) :
    (cEX (w := w) n m P).cost ≤ 2 ^ 240 * (n * C) := by
  have h := cost_extC (w := w) n (3 * n + 3 * m) (3 * (2 * P) + 3 + 0)
  unfold cEX
  set A := 10 ^ 65
  set N := 3 * (2 * P) + 3 + 0 + n with hN
  have hN1 : N ≤ 101 * n := by omega
  have t1 : A * 4 * N * Nat.clog 2 N ≤ 4 * 101 * 7 * A * (n * C) := by
    calc A * 4 * N * Nat.clog 2 N ≤ A * 4 * (101 * n) * (7 * C) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hN1) hcl
      _ = 4 * 101 * 7 * A * (n * C) := by ring
  have hnC : n ≤ n * C := Nat.le_mul_of_pos_right n hC
  have hA : 2 * (4 * 101 * 7 * A) + 2000 ≤ 2 ^ 240 := by simp only [A]; norm_num
  have t5 : (2 * (4 * 101 * 7 * A) + 2000) * (n * C) ≤ 2 ^ 240 * (n * C) :=
    Nat.mul_le_mul_right _ hA
  nlinarith

/-! ### Addresses -/

theorem hashTr_addr (n d : ℕ) : ∀ e ∈ hashTr n d, e.2 < d + 32 * n := by
  intro e he
  simp only [hashTr, List.mem_flatMap, List.mem_range, hTr, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨i, hi, he⟩ := he
  rcases he with rfl | rfl | rfl <;> simp [cl] <;> omega

theorem hashTr_length (n d : ℕ) : (hashTr n d).length = 3 * n := by
  simp [hashTr, hTr, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

theorem sTr_addr (bA m : ℕ) : ∀ e ∈ sTr bA 0 m, e.2 < bA + m := by
  intro e he
  simp only [sTr, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he; simp; omega

theorem sTr_length (bA k m : ℕ) : (sTr bA k m).length = m := by simp [sTr]

/-- Every address of the build trace is at most the count cell. -/
theorem tbX_addr (n P s m : ℕ) (hP : 3 ≤ P) (hm : m ≤ n) :
    ∀ e ∈ tbX (w := w) n P s m, e.2 < aCX n m P + 1 := by
  have hd : dX n m P + 16 * (2 * n + 3) ≤ aCX n m P + 1 := by unfold aCX bAX; omega
  intro e he
  simp only [tbX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (((h | h) | h) | h) | h
  · have := hashTr_addr n (dX n m P) e h; omega
  · exact trace_addr _ (addr_b1C _ _ _ _ _ _ _ _ hd hm (by omega)) e h
  · subst h; simp
  · have := sTr_addr (bAX n m P) m e h; unfold aCX; omega
  · exact trace_addr _ (addr_b2C _ _ _ _ _ (by unfold aCX bAX; omega) hm
      (by unfold aCX bAX dX; omega)) e h

theorem cEX_addr (n m P : ℕ) : ∀ e ∈ circTrace (cEX (w := w) n m P), e.2 < aCX n m P + 1 :=
  trace_addr _ (addr_extC _ _ _ _ (by unfold aCX bAX dX; omega) (by unfold aCX bAX dX; omega))

theorem tbX_length (n P s m : ℕ) : (tbX (w := w) n P s m).length =
    3 * n + 2 * (cB1X (w := w) n P s m).cost + 1 + m + 2 * (cB2X (w := w) n P m).cost := by
  simp only [tbX, List.length_append, hashTr_length, circTrace_length, sTr_length,
    List.length_singleton]

end OblivRAMLib2.CkxM

end


-- ===== Solutions.OblivRAMLib2.Lift =====
section

/-! # OblivRAMLib2.Lift — tables that export nothing

If Build leaves the stash cells `[3n, 3n + 3m₁ + 3m₂)` empty, the exported-stash experiment is
the published one with two empty stashes attached (`realWithX_lift`). Hence `HTSecure` gives
`HTSecureX` (kernel: place nothing) and `HTCost` plus an address bound gives `HTCostX`. -/

set_option autoImplicit false

namespace OblivRAMLib2.Lift

open OblivRAM OblivHT OblivHT2 OblivRAMLib

variable {w n K : ℕ}

def liftO {m₁ m₂ : ℕ} : Option (Outcome w n) → Option (OutcomeX w n m₁ m₂)
  | none => none
  | some (tb, h, out, te) => some (tb, fun _ => none, fun _ => none, h, out, te)

theorem findKey_nones {m : ℕ} (k : Word w) : findKey (fun _ : Fin m => (none : Elem w)) k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, h⟩; simp at h

theorem lookupCmdX_nones {m₁ m₂ : ℕ} (q : Option (Word w)) :
    lookupCmdX (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => (none : Elem w)) q =
      lookupCmd q := by
  cases q with
  | none => rfl
  | some k => simp [lookupCmdX, findKey_nones]

theorem combAnswer_nones {m₁ m₂ : ℕ} (q x : Option (Word w)) :
    combAnswer (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => (none : Elem w)) q x = x := by
  cases q with
  | none => rfl
  | some k => simp [combAnswer, findKey_nones]

theorem realLookupsX_nones {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) : ∀ T r mem h,
    realLookupsX M fuel O a (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => none) T r mem h =
      realLookups M fuel O a T r mem h := by
  intro T
  induction T with
  | zero => intro r mem h; rfl
  | succ T ih =>
    intro r mem h
    simp only [realLookupsX, realLookups, lookupCmdX_nones, combAnswer_nones]
    congr 1; funext x
    rcases x with _ | ⟨r', mem', tr⟩
    · rfl
    · exact ih _ _ _

/-- Build leaves both stash regions empty. -/
def NoStash (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) : Prop :=
  ∀ (O : Oracle w) (I : Fin n → Elem w) (x : Regs w K × Mem w × Trace),
    some x ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support →
      readArrAt (3 * n) m₁ x.2.1 = (fun _ => none) ∧
        readArrAt (3 * n + 3 * m₁) m₂ x.2.1 = (fun _ => none)

theorem realWithX_lift {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (hz : NoStash (n := n) m₁ m₂ M fuel)
    (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ M fuel O a T π = (realWith M fuel O a T π).map liftO := by
  unfold realWithX realWith
  rw [PMF.map_bind]
  apply TwoChoice.bind_congr_support
  rintro (_ | ⟨r1, mem1, tb⟩) hx
  · simp [PMF.pure_map, liftO]
  · obtain ⟨h1, h2⟩ := hz O (a.input ∘ π) (r1, mem1, tb) hx
    simp only [h1, h2, realLookupsX_nones, PMF.map_bind]
    congr 1; funext y
    rcases y with _ | ⟨r2, mem2, h⟩
    · simp [PMF.pure_map, liftO]
    · simp only [PMF.map_comp]
      congr 1; funext z
      rcases z with _ | ⟨_, mem3, te⟩ <;> rfl

theorem close_map {α β : Type*} {p q : PMF α} {ε : ℝ} (f : α → β) (h : Close p q ε) :
    Close (p.map f) (q.map f) ε := by
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h _

/-- The kernel that places nothing. -/
noncomputable def kap0 (m₁ m₂ : ℕ) : StashKernel w n m₁ m₂ := fun _ _ _ _ => PMF.pure (fun _ => none, fun _ => none)

theorem kap0_ok (m₁ m₂ : ℕ) : KernelOK (kap0 (w := w) (n := n) m₁ m₂) := by
  intro I Q tb h f hf
  simp only [kap0, PMF.support_pure, Set.mem_singleton_iff] at hf
  subst hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all

theorem idealExpX_kap0 {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace)) (a : OblivHT.Adversary w n)
    (T : ℕ) : idealExpX m₁ m₂ Sim (kap0 m₁ m₂) a T = (OblivHT.idealExp Sim a T).map liftO := by
  unfold idealExpX OblivHT.idealExp kap0
  rw [PMF.map_bind]
  congr 1; funext S
  rw [PMF.pure_bind]
  rw [OblivRAMLib.bind_const_eq _ _ _ (fun σ₁ => OblivRAMLib.bind_const_eq _ _
    ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) =>
      (some ((S.getD 0 []), (fun _ => none), (fun _ => none),
        idealLookups a (fun i => S.getD i []) T [],
        unvisited a.input (queried a (idealLookups a (fun i => S.getD i []) T [])) ∘ ⇑σ,
        S.getD (T + 1) []) : Option (OutcomeX w n m₁ m₂))) (fun σ₂ => ?_))]
  · have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a :
        PMF (Fin n → Fin n)) = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun a : Equiv.Perm (Fin n) => ⇑a) := PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp, PMF.map_comp]
    rfl
  · congr 1; funext σ
    have hP : ∀ i : Fin n, ¬ (Placed (fun _ : Fin m₁ => (none : Option (Fin n))) i ∨
        Placed (fun _ : Fin m₂ => (none : Option (Fin n))) i) := by
      rintro i (⟨p, hp⟩ | ⟨p, hp⟩) <;> simp at hp
    simp only [hP, if_false]
    rfl

theorem secureX_of_secure {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (ε : ℝ)
    (hz : NoStash (n := n) m₁ m₂ M fuel) (h : HTSecure n M fuel ε) :
    HTSecureX n m₁ m₂ M fuel ε := by
  obtain ⟨Sim, hS⟩ := h
  refine ⟨Sim, kap0 m₁ m₂, kap0_ok m₁ m₂, fun a T ha => ?_⟩
  have hr : realExpX m₁ m₂ M fuel a T = (OblivHT.realExp M fuel a T).map liftO := by
    unfold realExpX OblivHT.realExp
    simp only [PMF.map_bind, realWithX_lift M fuel hz]
  rw [hr, idealExpX_kap0]
  exact close_map _ (hS a T ha)

theorem costX_of_cost {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ)
    (hz : NoStash (n := n) m₁ m₂ M fuel) (h : HTCost n M fuel Cb Cl Ce)
    (hsp : ∀ (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
      (x : Outcome w n), some x ∈ (realWith M fuel O a T π).support →
        ∀ e ∈ x.1 ++ x.2.1.flatMap (fun p => p.2) ++ x.2.2.2, e.2 < Sp) :
    HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp := by
  intro O a T π x hx
  rw [realWithX_lift M fuel hz, PMF.support_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rcases y with _ | ⟨tb, hh, out, te⟩
  · exact absurd hyx (by simp [liftO])
  · simp only [liftO, Option.some.injEq] at hyx
    subst hyx
    obtain ⟨c1, c2, c3⟩ := h O a T π _ hy
    exact ⟨c1, c2, c3, hsp O a T π _ hy⟩

end OblivRAMLib2.Lift

end


-- ===== Solutions.OblivRAMLib2.ScanX =====
section

/-! # OblivRAMLib2.ScanX — the full-scan table in the composable interface

`scan_x`: for `2 ≤ w`, `n < 2^w` and any `m₁ m₂`, the 960-register full-scan table makes no
oracle query, exports nothing, is perfectly `HTSecureX`-secure, and has Build/Extract cost `0`,
Lookup cost `4n` and space `3n`. Monotonicity lemmas for `HTCostX` / `HTSecureX`. -/

set_option autoImplicit false

namespace OblivRAMLib2.ScanX

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Lift

variable {w n K : ℕ}

theorem htCostX_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {Cb Cl Ce Cb' Cl' Ce' : ℝ}
    {Sp Sp' : ℕ} (h : HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp) (h1 : Cb ≤ Cb') (h2 : Cl ≤ Cl')
    (h3 : Ce ≤ Ce') (h4 : Sp ≤ Sp') : HTCostX n m₁ m₂ M fuel Cb' Cl' Ce' Sp' := by
  intro O a T π x hx
  obtain ⟨c1, c2, c3, c4⟩ := h O a T π x hx
  exact ⟨c1.trans h1, fun p hp => (c2 p hp).trans h2, c3.trans h3, fun e he => by
    have := c4 e he; omega⟩

theorem htSecureX_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {ε ε' : ℝ}
    (h : HTSecureX n m₁ m₂ M fuel ε) (hε : ε ≤ ε') : HTSecureX n m₁ m₂ M fuel ε' := by
  obtain ⟨Sim, κ, hκ, hS⟩ := h
  exact ⟨Sim, κ, hκ, fun a T ha => close_mono (hS a T ha) hε⟩

theorem scan_noQuery (r : Rg w) (x : Fin 3 → Word w) (nx : Word w → Rg w) :
    (scanHT w n).step r ≠ .query x nx := by
  unfold scanHT
  simp only
  split_ifs <;> simp

theorem elemTrace_lt (i : ℕ) (hi : i < n) : ∀ e ∈ elemTrace i, e.2 < 3 * n := by
  intro e he
  simp only [elemTrace, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem scanTr_lt : ∀ e ∈ scanTr n, e.2 < 3 * n := by
  intro e he
  simp only [scanTr, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, hi, he⟩ := he
  exact elemTrace_lt i hi e he

theorem loadArr_high (hw : 1 ≤ w) (I : Fin n → Elem w) (base m : ℕ) (hb : 3 * n ≤ base) :
    readArrAt base m (loadArr I) = fun _ => none := by
  funext i
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  simp only [readArrAt, decElem]
  have : loadArr I (base + 3 * i + 0) = Word.zero w := by
    simp only [loadArr]; rw [dif_neg (by omega)]
  rw [if_neg]
  simpa using fun h' => hz (this.symm.trans (by simpa using h'))

theorem scan_x (hw : 2 ≤ w) (hn : n < 2 ^ w) (m₁ m₂ : ℕ) :
    ∃ fuel, (∀ τ b : ℕ, QueriesWithin (scanHT w n) τ b 2) ∧
      HTCostX n m₁ m₂ (scanHT w n) fuel 0 (4 * n) 0 (3 * n) ∧
      HTSecureX n m₁ m₂ (scanHT w n) fuel 0 := by
  have hz : NoStash (n := n) m₁ m₂ (scanHT w n) (4 * n + 2) := by
    intro O I x hx
    rw [build_run hw hn, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    exact ⟨loadArr_high (by omega) I _ _ le_rfl, loadArr_high (by omega) I _ _ (by omega)⟩
  refine ⟨4 * n + 2, fun τ b r x nx h => absurd h (scan_noQuery r x nx), ?_, ?_⟩
  · apply costX_of_cost _ _ _ _ _ _ hz
    · intro O a T π x hx
      obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w))
        (loadArr (a.input ∘ π)) [] (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _)
        (fun i => Or.inr rfl)
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [Option.some.injEq] at hx
      subst hx
      refine ⟨by simp, fun p hp => ?_, by simp⟩
      simp only [List.nil_append] at hp
      rw [htr p hp, scanTr_length]; push_cast; rfl
    · intro O a T π x hx
      obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w))
        (loadArr (a.input ∘ π)) [] (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _)
        (fun i => Or.inr rfl)
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [Option.some.injEq] at hx
      subst hx
      intro e he
      simp only [List.nil_append, List.append_nil, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      rw [htr p hp] at he
      exact scanTr_lt e he
  · apply secureX_of_secure _ _ _ hz
    exact (scan_ht w n hw hn).2

end OblivRAMLib2.ScanX

end


-- ===== Solutions.OblivRAMLib2.CkxSmall =====
section

/-! # OblivRAMLib2.CkxSmall — `cuckoo_ht_x` when `4n ≤ 2^1100` (full-scan table) -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxSmall

open OblivRAM OblivHT OblivHT2 OblivRAMLib2.ScanX OblivRAMLib2.ScanHT2

theorem cuckoo_ht_x_small (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hsm : 4 * n ≤ 2 ^ 1100) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  have hw2 : 2 ≤ w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnl : n < 2 ^ w := by omega
  obtain ⟨fuel, hq, hc, hs⟩ := scan_x hw2 hnl (min (4 * (s + 1)) n) 0
  refine ⟨fun _ _ => scanHT w n, fuel, fun τ b _ _ => ⟨hq τ b, ?_, ?_⟩⟩
  · have hB : (0 : ℝ) ≤ 2 ^ 1100 * n * (Nat.clog 2 n + 1) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    refine htCostX_mono hc hB ?_ hB ?_
    · exact_mod_cast hsm
    · have h3 : 3 ≤ 2 ^ 1100 := le_trans (by norm_num : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      exact Nat.mul_le_mul_right n h3
  · refine htSecureX_mono hs (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _))

end OblivRAMLib2.CkxSmall

end


-- ===== Solutions.OblivRAMLib2.Retag =====
section

/-! # OblivRAMLib2.Retag — instance tags by rewriting oracle queries

`retag g M` replaces every query `x` of `M` by `g x`; its runs with oracle `O` are the runs of
`M` with oracle `O ∘ g` (`run_retag`). With `tagF τ b x = (x 0, b + [x 1 ≠ 0], τ)` the machine
queries only `(·, b or b+1, τ)` (`queriesWithin_retag`), the tagged two-choice hash is uniform
(`hshT_uniform`), the Cuckoo failure probability is unchanged (`goodC_tag_prob`), and a `SpecX`
transfers (`specX_retag`). -/

set_option autoImplicit false

namespace OblivRAMLib2.Retag

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)

variable {w n K : ℕ}

def retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) : Machine w K where
  step r := match M.step r with
    | .query x nx => .query (g x) nx
    | op => op

theorem run_retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) (O : Oracle w) :
    ∀ fuel r m, (retag g M).run O fuel r m = M.run (O ∘ g) fuel r m := by
  intro fuel
  induction fuel with
  | zero => intro r m; rfl
  | succ f ih =>
    intro r m
    have hs : (retag g M).step r = match M.step r with
      | .query x nx => .query (g x) nx
      | op => op := rfl
    cases h : M.step r with
    | halt => rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
    | read a nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | write a v nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | sample m hm nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | query x nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih, Function.comp]

/-- The instance tag map. -/
def tagF (τ b : ℕ) (x : Fin 3 → Word w) : Fin 3 → Word w :=
  ![x 0, Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1), Word.ofNat w τ]

theorem queriesWithin_retag (τ b : ℕ) (hτ : τ < 2 ^ w) (hb : b + 2 ≤ 2 ^ w) (M : Machine w K) :
    QueriesWithin (retag (tagF τ b) M) τ b 2 := by
  intro r x nx h
  have hs : (retag (tagF τ b) M).step r = match M.step r with
      | .query x nx => .query (tagF τ b x) nx
      | op => op := rfl
  rw [hs] at h
  cases hM : M.step r with
  | query x' nx' =>
    rw [hM] at h
    simp only [Op.query.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hv : ∀ c, c ≤ 1 → (Word.ofNat w (b + c)).val = b + c :=
      fun c hc => Nat.mod_eq_of_lt (by omega)
    have hτv : (Word.ofNat w τ).val = τ := Nat.mod_eq_of_lt hτ
    simp only [tagF, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨hτv, ?_, ?_⟩ <;> split_ifs <;> simp only [Matrix.cons_val_zero] <;>
      rw [hv _ (by omega)] <;> omega
  | halt => rw [hM] at h; exact absurd h (by simp)
  | read a nx' => rw [hM] at h; exact absurd h (by simp)
  | write a v nx' => rw [hM] at h; exact absurd h (by simp)
  | sample m hm nx' => rw [hM] at h; exact absurd h (by simp)

theorem tag_inj (τ b : ℕ) (hw : 1 ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    Function.Injective (Sum.elim (fun k => tagF τ b (hp0 k)) (fun k => tagF τ b (hp1 k)) :
      Word w ⊕ Word w → (Fin 3 → Word w)) := by
  have hz : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hne : Word.ofNat w (b + 0) ≠ Word.ofNat w (b + 1) := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rintro (x | x) (y | y) hxy
  · have := congrFun hxy 0; simp [tagF, hp0] at this; rw [this]
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this hne
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this.symm hne
  · have := congrFun hxy 0; simp [tagF, hp1] at this; rw [this]

/-- The tagged hash. -/
def hshT (j τ b : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  hsh j (O ∘ tagF τ b) k

theorem hshT_uniform {j : ℕ} (τ b : ℕ) (hw : 1 ≤ w) (hj : j ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hshT j τ b) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hshT j τ b O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hshT j τ b ⁻¹' E)).toReal =
      uprob (fun O => hshT j τ b O ∈ E) := h1
  rw [h1', h2]
  have k1 := uprob_restrict (X := Word w) _ (tag_inj τ b hw hb)
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hshT j τ b O ∈ E) =
      uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp

/-- `GoodC` through the hash only. -/
def GoodH {j : ℕ} (s : ℕ) (F : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) → asg i = none ∨ asg i = some (F k).1 ∨ asg i = some (F k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s

theorem goodC_eq (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) :
    GoodC j s O I = GoodH s (hsh j O) I := rfl

theorem goodC_tag_prob (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (I : Fin n → Elem w) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s (O ∘ tagF τ b) I}).toReal =
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal := by
  have e1 : {O : Oracle w | ¬ GoodC j s (O ∘ tagF τ b) I} =
      hshT j τ b ⁻¹' {F | ¬ GoodH s F I} := rfl
  have e2 : {O : Oracle w | ¬ GoodC j s O I} = hsh j ⁻¹' {F | ¬ GoodH s F I} := rfl
  rw [e1, e2, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
    hshT_uniform τ b hw hj hb, hsh_uniform hw hj]

/-! ## Transfer of the spec and of the experiments -/

open OblivRAMLib2.SecX

theorem specX_retag {j m₁ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
    (S : SpecX M fuel j m₁ H Rep Good St tb te LT) :
    SpecX (retag g M) fuel j m₁ (fun O => H (O ∘ g)) (fun O => Rep (O ∘ g))
      (fun O => Good (O ∘ g)) (fun O => St (O ∘ g)) tb te LT where
  stash O I hI hG := S.stash (O ∘ g) I hI hG
  build O I π hI hG := by
    obtain ⟨μ, h1, h2, h3⟩ := S.build (O ∘ g) I π hI hG
    exact ⟨μ, by rw [run_retag]; exact h1, h2, h3⟩
  lookup O X r m k c hc hR := by
    obtain ⟨r', m', h1, h2, h3⟩ := S.lookup (O ∘ g) X r m k c hc hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2, h3⟩
  lookupNone O X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.lookupNone (O ∘ g) X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
  extract O X r m hR := by
    obtain ⟨r', m', h1, h2⟩ := S.extract (O ∘ g) X r m hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2⟩

theorem realLookupsX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) : ∀ T r m h,
    realLookupsX (retag g M) fuel O a S₁ S₂ T r m h = realLookupsX M fuel (O ∘ g) a S₁ S₂ T r m h := by
  intro T
  induction T with
  | zero => intro r m h; rfl
  | succ T ih =>
    intro r m h
    simp only [realLookupsX, run_retag]
    congr 1; funext x
    rcases x with _ | ⟨r', m', tr⟩
    · rfl
    · exact ih _ _ _

theorem realWithX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ (retag g M) fuel O a T π = realWithX m₁ m₂ M fuel (O ∘ g) a T π := by
  unfold realWithX
  simp only [run_retag, realLookupsX_retag]

theorem htCostX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ) (h : HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp) :
    HTCostX n m₁ m₂ (retag g M) fuel Cb Cl Ce Sp := by
  intro O a T π x hx
  rw [realWithX_retag] at hx
  exact h (O ∘ g) a T π x hx

end OblivRAMLib2.Retag

end


-- ===== Solutions.OblivRAMLib2.SecXB =====
section

/-! # OblivRAMLib2.SecXB — `HTSecureX` from `SpecX`

`secureX_of_spec`: a machine meeting `SpecX` (with a uniformly distributed hash `H`) is
`Pr[¬ Good]`-secure in the sense of `HTSecureX n m₁ 0`. Simulator: `TwoChoice.Sim`; kernel:
the conditional law of the stashed set given the lookup history (`kapX`). -/

set_option autoImplicit false

namespace OblivRAMLib2.SecX

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil idealLookups_congr)

variable {w n K : ℕ}

/-- The queried keys `Q` are consistent with the recorded traces of `h` under hash `O'`. -/
def condQ {j : ℕ} (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (Q : List (Option (Word w)))
    (O' : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (h : LHist w) : Prop :=
  ∀ (i : ℕ) (d : Word w), Q[i]? = some (some d) → ∀ e : Option (Word w) × Trace, e ∈ h[i]? → LT (O' d) = e.2

/-- The stashed set, clipped to admissible sets. -/
noncomputable def clipS {m₁ : ℕ} (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (O : Oracle w) (I : Fin n → Elem w) : Finset (Fin n) := by
  classical
  exact if (St O I).card ≤ m₁ ∧ ∀ i ∈ St O I, I i ≠ none then St O I else ∅

theorem clipS_ok {m₁ : ℕ} (St : Oracle w → (Fin n → Elem w) → Finset (Fin n)) (O : Oracle w)
    (I : Fin n → Elem w) : (clipS (m₁ := m₁) St O I).card ≤ m₁ ∧
      ∀ i ∈ clipS (m₁ := m₁) St O I, I i ≠ none := by
  unfold clipS; split_ifs with h
  · exact h
  · simp

open Classical in
/-- Conditional law of the stashed set given the history. -/
noncomputable def kapS {j m₁ : ℕ} (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (I : Fin n → Elem w) (Q : List (Option (Word w))) (h : LHist w) : PMF (Finset (Fin n)) :=
  if hE : (Finset.univ.filter fun O => condQ LT Q (H O) h).Nonempty then
    (PMF.uniformOfFinset _ hE).map fun O => clipS (m₁ := m₁) St O I
  else PMF.pure ∅

noncomputable def kapX {j m₁ : ℕ} (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n)) :
    StashKernel w n m₁ 0 := fun I Q _ h =>
  (kapS (m₁ := m₁) H LT St I Q h).map fun S => (canon m₁ S, fun _ => none)

theorem kapS_support {j m₁ : ℕ} (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (I : Fin n → Elem w) (Q : List (Option (Word w))) (h : LHist w) (S : Finset (Fin n))
    (hS : S ∈ (kapS (m₁ := m₁) H LT St I Q h).support) :
    S.card ≤ m₁ ∧ ∀ i ∈ S, I i ≠ none := by
  classical
  unfold kapS at hS
  split_ifs at hS with hE
  · rw [PMF.support_map] at hS
    obtain ⟨O, -, rfl⟩ := hS
    exact clipS_ok St O I
  · simp at hS; subst hS; simp

theorem placed_canon {m₁ : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ m₁) (i : Fin n) :
    Placed (canon m₁ S) i ↔ i ∈ S := by
  have h := injP_canon (m := m₁) S hS
  constructor
  · rintro ⟨p, hp⟩; exact h.2.1 p i hp
  · intro hi; exact h.2.2 i hi

theorem kapX_ok {j m₁ : ℕ} (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n)) :
    KernelOK (kapX (m₁ := m₁) H LT St) := by
  intro I Q tb h f hf
  unfold kapX at hf
  rw [PMF.support_map] at hf
  obtain ⟨S, hS, rfl⟩ := hf
  obtain ⟨hc, hr⟩ := kapS_support H LT St I Q h S hS
  have hinj := injP_canon (m := m₁) S hc
  refine ⟨fun p q i hp hq => hinj.1 p q i hp hq, fun p _ i hp => p.elim0, fun _ q _ _ _ => q.elim0,
    fun p i hp => ?_, fun p => p.elim0⟩
  have := hr i (hinj.2.1 p i hp)
  exact Option.isSome_iff_ne_none.mpr this

theorem cond_iff {j : ℕ} (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)
    (O' : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (h : LHist w) :
    OblivRAMLib2.SecXCond.cond a.next LT O' [] h ↔ condQ LT (queried a h) O' h := by
  unfold OblivRAMLib2.SecXCond.cond condQ
  constructor
  · intro hc i d hq e he
    have hi : i < h.length := by
      by_contra hi; rw [List.getElem?_eq_none (by omega)] at he; simp at he
    have : (queried a h)[i]? = some (a.next (h.take i)) := by
      simp [queried, hi]
    rw [this] at hq
    exact hc i d (Nat.zero_le _) (Option.some.inj hq) e he
  · intro hc i d _ hq e he
    have hi : i < h.length := by
      by_contra hi; rw [List.getElem?_eq_none (by omega)] at he; simp at he
    exact hc i d (by simp [queried, hi, hq]) e he

theorem unv_dropS (S : Finset (Fin n)) (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (i : Fin n) : unvisited (dropS S I) Q i = if i ∈ S then none else unvisited I Q i := by
  classical
  unfold unvisited dropS
  split_ifs <;> rfl

theorem fin0_eq {β : Type*} (f g : Fin 0 → β) : f = g := funext fun i => i.elim0

variable {M : Machine w K} {fuel j m₁ : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
  {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}

/-- The real experiment with a good oracle, as a process over the stash law and `realP`. -/
theorem realWithX_eq (hw : 2 ≤ w) (S : SpecX M fuel j m₁ H Rep Good St tb te LT)
    (a : OblivHT.Adversary w n) (ha : Valid a) (O : Oracle w) (hG : Good O a.input) (T : ℕ)
    (π : Equiv.Perm (Fin n)) :
    realWithX m₁ 0 M fuel O a T π = (stashLaw m₁ a.input (St O a.input) π).bind fun S₁ =>
      (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).map
        (GX m₁ tb te a S₁ (fun i => i.elim0) (dropS (St O a.input) a.input) π) := by
  obtain ⟨hc, -⟩ := S.stash O a.input ha.1 hG
  obtain ⟨μ, hrun, hR, hlaw⟩ := S.build O a.input π ha.1 hG
  unfold realWithX
  rw [hrun, PMF.bind_map, ← hlaw, PMF.bind_map]
  apply bind_congr_support
  intro x hx
  simp only [Function.comp]
  have hS₁ : StashOK a.input (St O a.input) (readArrAt (3 * n) m₁ x.2) := by
    apply stashLaw_support a.input _ hc π
    rw [← hlaw, PMF.support_map]; exact ⟨x, hx, rfl⟩
  have hR' : Rep O (unvisited (dropS (St O a.input) a.input) (queried a []) ∘ π) x.1 x.2 := by
    have hq : queried a [] = [] := rfl
    rw [hq, unvisited_nil]; exact hR x hx
  have := lookupsX_eq hw S ha O π (St O a.input) _ hS₁ (readArrAt (3 * n + 3 * m₁) 0 x.2) T [] x.1
    x.2 hR'
  rw [fin0_eq (readArrAt (3 * n + 3 * m₁) 0 x.2) (fun i => i.elim0)] at this ⊢
  exact this

end OblivRAMLib2.SecX

namespace OblivRAMLib2.SecX

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil idealLookups_congr)

variable {w n K : ℕ}

theorem dite_set_congr {Ω β : Type*} (s t : Finset Ω) (hst : s = t) (g : Ω → β) (p : PMF β) :
    (if hs : s.Nonempty then (PMF.uniformOfFinset s hs).map g else p) =
      (if ht : t.Nonempty then (PMF.uniformOfFinset t ht).map g else p) := by
  subst hst; rfl

variable {M : Machine w K} {fuel j m₁ : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
  {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}

theorem kappa_eq (a : OblivHT.Adversary w n) (h : LHist w) :
    OblivRAMLib2.SecXCond.kappa a.next LT H (fun O => clipS (m₁ := m₁) St O a.input) ∅ h =
      kapS (m₁ := m₁) H LT St a.input (queried a h) h := by
  classical
  unfold OblivRAMLib2.SecXCond.kappa kapS
  apply dite_set_congr
  apply Finset.filter_congr
  intro O _
  exact cond_iff LT a (H O) h

/-- **Security from the functional spec with an exported stash.** -/
theorem secureX_of_spec (hw : 2 ≤ w) (S : SpecX M fuel j m₁ H Rep Good St tb te LT)
    (hH : (PMF.uniformOfFintype (Oracle w)).map H =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)))
    (ε : ℝ) (hε : ∀ I : Fin n → Elem w, DistinctKeys I →
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ Good O I}).toReal ≤ ε) :
    HTSecureX n m₁ 0 M fuel ε := by
  classical
  refine ⟨Sim tb te LT, kapX (m₁ := m₁) H LT St, kapX_ok H LT St, fun a T ha => ?_⟩
  set I := a.input with hI
  let S₂0 : Fin 0 → Elem w := fun i => i.elim0
  set Hy : Oracle w → PMF (Option (OutcomeX w n m₁ 0)) := fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
      (stashLaw m₁ I (clipS (m₁ := m₁) St O I) π).bind fun S₁ =>
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).map
          (GX m₁ tb te a S₁ S₂0 (dropS (clipS (m₁ := m₁) St O I) I) π) with hHydef
  have hclose : Close (realExpX m₁ 0 M fuel a T) ((PMF.uniformOfFintype (Oracle w)).bind Hy) ε := by
    refine close_mono (close_bind_of_eq_off _ _ Hy {O | ¬ Good O I} ?_) (hε _ ha.1)
    intro O hO
    simp only [Set.mem_ofPred_eq, not_not] at hO
    have hcl : clipS (m₁ := m₁) St O I = St O I := by
      unfold clipS; rw [if_pos (S.stash O I ha.1 hO)]
    refine congrArg (PMF.bind _) (funext fun π => ?_)
    rw [hcl]
    exact realWithX_eq hw S a ha O hO T π
  set Ψ : Finset (Fin n) → LHist w → PMF (Option (OutcomeX w n m₁ 0)) := fun Sx h =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun σ₁ : Equiv.Perm (Fin m₁) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) =>
        some (tb, placeArr I (canon m₁ Sx ∘ ⇑σ₁), S₂0, h,
          unvisited (dropS Sx I) (queried a h) ∘ ⇑σ, te) with hΨdef
  have hHy : ∀ O, Hy O = (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).bind
      (fun h => Ψ (clipS (m₁ := m₁) St O I) h) := by
    intro O
    set Sx := clipS (m₁ := m₁) St O I
    have hc := (clipS_ok (m₁ := m₁) St O I).1
    have e1 : ∀ π : Equiv.Perm (Fin n), (stashLaw m₁ I Sx π).bind (fun S₁ =>
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).map
          (GX m₁ tb te a S₁ S₂0 (dropS Sx I) π)) =
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).bind (fun h => (seqSub m₁ Sx.card).map
          (fun bits => GX m₁ tb te a (placeArr I (toFunL (spreadL bits (lidx π Sx)))) S₂0
            (dropS Sx I) π h)) := by
      intro π; unfold stashLaw; rw [PMF.bind_map]; exact bind_map_comm _ _ _
    show (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π => (stashLaw m₁ I Sx π).bind
      (fun S₁ => (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).map
          (GX m₁ tb te a S₁ S₂0 (dropS Sx I) π))) = _
    simp only [e1]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun h => ?_)
    have := stash_table_law m₁ Sx hc (unvisited (dropS Sx I) (queried a h))
      (fun i hi i' hi' => by rw [unv_dropS, unv_dropS, if_pos hi, if_pos hi'])
      (fun A Z => (some (tb, placeArr I A, S₂0, h, Z, te) : Option (OutcomeX w n m₁ 0)))
    exact this
  have hideal : (PMF.uniformOfFintype (Oracle w)).bind Hy =
      idealExpX m₁ 0 (Sim tb te LT) (kapX (m₁ := m₁) H LT St) a T := by
    rw [funext hHy]
    have hd := OblivRAMLib2.SecXCond.disint a.next (fun h => idealAnswer a.input (a.next h)) LT H
      (fun O => clipS (m₁ := m₁) St O I) ∅ T
    have e2 : (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).bind
          (fun h => Ψ (clipS (m₁ := m₁) St O I) h)) =
        ((PMF.uniformOfFintype (Oracle w)).bind (fun O =>
          (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).map
            (fun h => (h, clipS (m₁ := m₁) St O I)))).bind (fun p => Ψ p.2 p.1) := by
      rw [PMF.bind_bind]; simp only [PMF.bind_map]; rfl
    rw [e2]
    have e3 : nx j LT a = OblivRAMLib2.SecXCond.nxA (fun h => idealAnswer a.input (a.next h)) LT :=
      rfl
    rw [e3, hd, PMF.bind_bind]
    -- the marginal of the history is the ideal process
    have hlazy : (PMF.uniformOfFintype (Oracle w)).bind
        (fun O => OblivRAMLib.realP a.next (nx j LT a) (H O) T []) =
        OblivRAMLib.idealP (nx j LT a) T [] := by
      have := adaptive_lazy (D := Word w) (X := Fin (2 ^ j) × Fin (2 ^ j)) a.next (nx j LT a)
        (fun h => {k | some k ∈ queried a h})
        (fun h k hk => ha.2 h k hk)
        (fun h x k hk => by
          simp only [Set.mem_ofPred_eq, nx, queried_snoc, List.mem_append] at hk ⊢; exact Or.inl hk)
        (fun h k hk x => by simp [nx, queried_snoc, hk]) T []
      rw [← this, ← hH, PMF.bind_map]; rfl
    rw [← e3, hlazy, idealP_eq te LT a T []]
    simp only [OblivHT2.idealExpX, Sim, PMF.bind_map]
    apply bind_congr_support
    intro l hl
    have hlen := seqS_length T l hl
    simp only [Function.comp_apply]
    have hS : idealLookups a (fun i => (tb :: (l.map LT ++ [te])).getD i []) T [] =
        idealLookups a (fun i => (l.map LT ++ [te]).getD (i - 0 - 1) []) T [] := by
      apply idealLookups_congr
      intro i hi _
      simp only [List.length_nil] at hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    have hte : (tb :: (l.map LT ++ [te])).getD (T + 1) [] = te := by
      rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp [hlen])]
      simp [hlen]
    simp only [List.length_nil, hS, hte, List.getD_cons_zero]
    set h := idealLookups a (fun i => (l.map LT ++ [te]).getD (i - 0 - 1) []) T []
    rw [kappa_eq a h]
    unfold kapX
    rw [PMF.bind_map]
    apply bind_congr_support
    intro Sx hSx
    obtain ⟨hc, -⟩ := kapS_support H LT St I (queried a h) h Sx hSx
    simp only [Function.comp_apply, hΨdef]
    refine congrArg (PMF.bind _) (funext fun σ₁ => ?_)
    have htab : (fun i => if Placed (canon m₁ Sx) i ∨ Placed (fun _ : Fin 0 => (none : Option (Fin n))) i
        then none else unvisited a.input (queried a h) i) = unvisited (dropS Sx I) (queried a h) := by
      funext i
      rw [unv_dropS]
      have hp0 : ¬ Placed (fun _ : Fin 0 => (none : Option (Fin n))) i := fun ⟨p, _⟩ => p.elim0
      by_cases hi : i ∈ Sx
      · rw [if_pos (Or.inl ((placed_canon Sx hc i).mpr hi)), if_pos hi]
      · rw [if_neg (by rintro (h1 | h1); exacts [hi ((placed_canon Sx hc i).mp h1), hp0 h1]),
          if_neg hi]
    symm
    apply OblivRAMLib.bind_const_eq
    intro σ₂
    congr 1; funext σ
    rw [htab, fin0_eq ((placeArr a.input fun _ : Fin 0 => (none : Option (Fin n))) ∘ ⇑σ₂) S₂0]
    rfl
  rw [← hideal]; exact hclose

end OblivRAMLib2.SecX

end


-- ===== Solutions.OblivRAMLib2.CkxMain =====
section

/-! # OblivRAMLib2.CkxMain — `OptHT.cuckoo_ht_x`

Large regime (`4n > 2^1100`): the machine `MX` (with `c = ⌈log₂ n⌉`, `j = c + 4`, `P = 2^(c+3)`,
`m = min (4(s+1)) n`) meets `SpecX` and the cost/space interface; the instance family is
`retag (tagF τ b) MX`. Small regime: `cuckoo_ht_x_small`. -/

set_option autoImplicit false

namespace OblivRAMLib2.CkxMain

open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.CkxM OblivRAMLib2.CkShrink
open OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach OblivRAMLib2.Retag OblivRAMLib2.SecX OblivRAMLib.CkPos

theorem key_aux (T : ℕ) (h0 : T * 1001 ^ 2 < 2 ^ 1000) :
    ∀ k : ℕ, T * (k + 1001) ^ 2 < 2 ^ (k + 1000)
  | 0 => by simpa using h0
  | k + 1 => by
    have ih := key_aux T h0 k
    have hx : ∀ x : ℕ, 3 ≤ x → (x + 1) ^ 2 ≤ 2 * x ^ 2 := fun x hx => by nlinarith
    have h2 : (k + 1 + 1001) ^ 2 ≤ 2 * (k + 1001) ^ 2 := by
      rw [show k + 1 + 1001 = (k + 1001) + 1 by omega]; exact hx _ (by omega)
    have e : 2 ^ (k + 1 + 1000) = 2 * 2 ^ (k + 1000) := by
      rw [show k + 1 + 1000 = (k + 1000) + 1 by omega, pow_succ, Nat.mul_comm]
    rw [e]
    calc T * (k + 1 + 1001) ^ 2 ≤ T * (2 * (k + 1001) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = 2 * (T * (k + 1001) ^ 2) := Nat.mul_left_comm _ _ _
      _ < 2 * 2 ^ (k + 1000) := by omega

theorem key_c (c : ℕ) (hc : 1000 ≤ c) : 2 ^ 240 * (c + 1) ^ 2 < 2 ^ c := by
  have := key_aux (2 ^ 240) (by
    calc 2 ^ 240 * 1001 ^ 2 < 2 ^ 240 * 2 ^ 20 := by norm_num
      _ = 2 ^ 260 := by rw [← pow_add]
      _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) (c - 1000)
  rw [show c - 1000 + 1001 = c + 1 by omega, show c - 1000 + 1000 = c by omega] at this
  exact this

theorem p1100 {k : ℕ} (hk : k ≤ 1100) : 2 ^ k ≤ 2 ^ 1100 := Nat.pow_le_pow_right (by norm_num) hk

theorem e1100 : (2 : ℕ) ^ 1100 = 4 * 2 ^ 1098 := by
  rw [show (1100 : ℕ) = 2 + 1098 from rfl, pow_add]; norm_num

set_option maxHeartbeats 4000000 in
theorem cuckoo_ht_x_large (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hbig : ¬ 4 * n ≤ 2 ^ 1100) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  set c := Nat.clog 2 n with hc
  have hnc : n ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) n
  have hc1099 : 1099 ≤ c := by
    by_contra h
    have : 2 ^ c ≤ 2 ^ 1098 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := e1100
    omega
  have hn1 : 1 < n := by
    by_contra h
    have : (4 : ℕ) ≤ 2 ^ 1100 := le_trans (by norm_num : 4 ≤ 2 ^ 2) (p1100 (by norm_num))
    omega
  have hQn : 2 ^ (c - 1) < n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn1
    rwa [Nat.pred_eq_sub_one] at this
  set Q := 2 ^ (c - 1) with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have pw : ∀ k, 2 ^ (c + k) = 2 ^ (k + 1) * Q := fun k => by
    rw [hQ, ← pow_add]; congr 1; omega
  have e0 : 2 ^ c = 2 * Q := by have := pw 0; simpa using this
  have e1 := pw 1; have e3 := pw 3; have e4 := pw 4; have e5 := pw 5; have e7 := pw 7
  norm_num at e1 e3 e4 e5 e7
  have hcw : c + 4 < w := by
    have : 2 ^ (c + 4) < 2 ^ w := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  set C := c + 1 with hC
  set j := c + 4 with hj
  set P := 2 ^ (c + 3) with hPdef
  set m := min (4 * (s + 1)) n with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := min_le_right _ _
  have hPj : 2 * P = 2 ^ j := by rw [hPdef, hj, pow_succ]; ring
  have hc2 : Nat.clog 2 (2 * n) ≤ C := Nat.clog_le_of_le_pow (by rw [hC, e1]; omega)
  have hc5 : Nat.clog 2 (2 * n + P) ≤ 5 * C :=
    (Nat.clog_le_of_le_pow (y := c + 5) (by rw [e5]; omega)).trans (by omega)
  have hc7 : Nat.clog 2 (3 * (2 * P) + 3 + 0 + n) ≤ 7 * C :=
    (Nat.clog_le_of_le_pow (y := c + 7) (by rw [e7]; omega)).trans (by omega)
  have hB1 := cost_cB1X (w := w) n P s m C (by omega) hc2 hmn
  have hB2 := cost_cB2X (w := w) n P m C (by omega) hc2 hc5 (by omega) hmn
  have hE := cost_cEX (w := w) n m P C (by omega) hn (by omega) hc7
  have lB1 := length_le_cost _ (pos_cB1X (w := w) n P s m)
  have lB2 := length_le_cost _ (pos_cB2X (w := w) n P m)
  have lE := length_le_cost _ (pos_extC (w := w) n (3 * n + 3 * m) (3 * (2 * P) + 3 + 0))
  have hK : 2 ^ 240 * (n * C) < 2 ^ w * 2 ^ w := by
    have k := key_c c (by omega)
    have hC1 : C ≤ C * C := Nat.le_mul_of_pos_right _ (by omega)
    calc 2 ^ 240 * (n * C) ≤ 2 ^ 240 * (n * (C * C)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC1)
      _ = n * (2 ^ 240 * (c + 1) ^ 2) := by rw [hC]; ring
      _ ≤ 2 ^ c * (2 ^ 240 * (c + 1) ^ 2) := Nat.mul_le_mul_right _ hnc
      _ < 2 ^ c * 2 ^ c := Nat.mul_lt_mul_of_pos_left k (by positivity)
      _ ≤ 2 ^ w * 2 ^ w := by
        have : 2 ^ c ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul this this
  have hlen1 : (cB1X (w := w) n P s m).length < 2 ^ w * 2 ^ w := by omega
  have hlen2 : (cB2X (w := w) n P m).length < 2 ^ w * 2 ^ w := by omega
  have hlenE : (cEX (w := w) n m P).length < 2 ^ w * 2 ^ w := by unfold cEX at hE ⊢; omega
  obtain ⟨fuel, hfuel⟩ : ∃ f : ℕ, f = FX (w := w) n P s m +
    2 * OblivCircuit.Circuit.cost (cEX (w := w) n m P) + (cEX (w := w) n m P).length + 30 :=
    ⟨_, rfl⟩
  have hw5 : 5 ≤ w := by omega
  have hP3 : 3 ≤ P := by omega
  have hPn : P ≤ 16 * n := by omega
  -- space
  set T := 2 ^ 1100 * n with hT
  have h708 : 708 * n ≤ T := Nat.mul_le_mul_right _ (le_trans (by norm_num : 708 ≤ 2 ^ 10) (p1100 (by norm_num)))
  have hU : aCX n m P + 1 ≤ T := by unfold aCX bAX dX; omega
  have hspec := specX_inst (w := w) n s j P m fuel hw5 (by omega) (by omega) (by omega) hPj
    (by omega) hm1 hmn le_rfl hlen1 hlen2 hlenE (by omega) (by omega) (by omega)
  have hcost : HTCostX n m 0 (MX (w := w) n s j P m) fuel (tbX (w := w) n P s m).length 24
      (circTrace (cEX (w := w) n m P)).length T := by
    refine htcostX_of _ fuel _ _ 24 T RegOK ?_ ?_ ?_ ?_ ?_
    · intro O mem y hy
      obtain ⟨RR, hRok, hrun⟩ := build_runX (LyX n m j P) n (dX n m P) j m (aCX n m P) (bAX n m P)
        (cB1X n P s m) (cB2X n P m) (cEX n m P) hw5 (by omega) (by unfold dX; omega) (by omega)
        (det_b1C _ _ _ _ _ _ _) (arity_b1C _ _ _ _ _ _ _) hlen1
        (det_b2C _ _ _ _) (arity_b2C _ _ _ _) hlen2 O mem
      have hr := hrun (fuel - FX (w := w) n P s m)
      rw [show fuel - FX (w := w) n P s m + (n * 5 + 1 + (2 * OblivCircuit.Circuit.cost
        (cB1X (w := w) n P s m) + (cB1X (w := w) n P s m).length + 1) + 1 + (2 * m + 1) +
        (2 * OblivCircuit.Circuit.cost (cB2X (w := w) n P m) + (cB2X (w := w) n P m).length + 1 +
        1)) = fuel by unfold FX at hfuel ⊢; omega] at hr
      rw [setIn_build, show MX (w := w) n s j P m = cX (LyX n m j P) n (dX n m P) j m (aCX n m P)
        (bAX n m P) (cB1X n P s m) (cB2X n P m) (cEX n m P) from rfl, hr, PMF.support_map] at hy
      obtain ⟨bits, -, rfl⟩ := hy
      exact ⟨_, _, rfl, hRok bits⟩
    · intro O r mem x hx hR y hy
      obtain ⟨r', m', t, h1, h2, h3, h4⟩ := lookup_costMX n s j P m hw5 (by omega) hPj fuel
        (by omega) O r mem x hx hR y hy
      exact ⟨r', m', t, h1, h2, h3, fun e he => by have := h4 e he; unfold aCX bAX dX at hU; omega⟩
    · intro O r mem hR
      obtain ⟨r', he⟩ := extract_execX (LyX n m j P) n (dX n m P) j m (aCX n m P) (bAX n m P)
        (cB1X n P s m) (cB2X n P m) (cEX n m P) hw5 (OblivRAMLib.CExt.det_extC _ _ _)
        (OblivRAMLib.CExt.arity_extC _ _ _) hlenE O r mem hR fuel (by omega)
      exact ⟨_, _, he⟩
    · intro e he; have := tbX_addr (w := w) n P s m hP3 hmn e he; omega
    · intro e he; have := cEX_addr (w := w) n m P e he; omega
  -- numeric bounds
  have hnC : n ≤ n * C := Nat.le_mul_of_pos_right n (by omega)
  have hTC : 2 ^ 1100 * n * (Nat.clog 2 n + 1) = 2 ^ 1100 * (n * C) := by rw [← hc, hC]; ring
  have hp : (5 + 2 ^ 242) * (n * C) ≤ 2 ^ 1100 * (n * C) := Nat.mul_le_mul_right _ (by
    have h1 : 5 ≤ 2 ^ 241 := le_trans (by norm_num : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have h2 : 2 ^ 241 + 2 ^ 242 ≤ 2 ^ 243 := by
      rw [show (243 : ℕ) = 241 + 2 from rfl, show (242 : ℕ) = 241 + 1 from rfl, pow_add, pow_add]
      norm_num
    have := p1100 (k := 243) (by norm_num)
    omega)
  have hN1 : 1 ≤ n * C := le_trans hn hnC
  have hb : (tbX (w := w) n P s m).length ≤ 2 ^ 1100 * n * (Nat.clog 2 n + 1) := by
    rw [tbX_length, hTC]
    have hp' := hp
    rw [add_mul] at hp'
    have h4 : 2 ^ 242 * (n * C) = 4 * (2 ^ 240 * (n * C)) := by ring
    generalize 2 ^ 240 * (n * C) = X at *
    generalize 2 ^ 242 * (n * C) = Y at *
    generalize 2 ^ 1100 * (n * C) = Z at *
    generalize n * C = N at *
    omega
  have he : (circTrace (cEX (w := w) n m P)).length ≤ 2 ^ 1100 * n * (Nat.clog 2 n + 1) := by
    rw [circTrace_length, hTC]
    have hp' := hp
    rw [add_mul] at hp'
    have h4 : 2 ^ 242 * (n * C) = 4 * (2 ^ 240 * (n * C)) := by ring
    generalize 2 ^ 240 * (n * C) = X at *
    generalize 2 ^ 242 * (n * C) = Y at *
    generalize 2 ^ 1100 * (n * C) = Z at *
    generalize n * C = N at *
    omega
  have hl : (24 : ℕ) ≤ 2 ^ 1100 := le_trans (by norm_num : 24 ≤ 2 ^ 5) (p1100 (by norm_num))
  have h16 : 16 * n ≤ 2 ^ j := by rw [hj, e4]; omega
  refine ⟨fun τ b => retag (tagF τ b) (MX (w := w) n s j P m), fuel,
    fun τ b hτ hb' => ⟨queriesWithin_retag τ b hτ hb' _, ?_, ?_⟩⟩
  · refine htCostX_retag _ _ _ _ _ _ _ (ScanX.htCostX_mono hcost ?_ ?_ ?_ le_rfl)
    · exact_mod_cast hb
    · exact_mod_cast hl
    · exact_mod_cast he
  · have hS := specX_retag (tagF (w := w) τ b) (MX (w := w) n s j P m) fuel _ _ _ _ _ _ _ hspec
    refine secureX_of_spec (by omega) hS (hshT_uniform τ b hw (by omega) hb') _ (fun I hI => ?_)
    have := goodC_tag_prob hw (j := j) (s := s) (by omega) τ b hb' I
    simp only [Function.comp_def] at this ⊢
    rw [this]
    exact CuckooHT.goodC_bound hw (by omega) (by omega) h16 I hI

theorem cuckoo_ht_x (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  by_cases h : 4 * n ≤ 2 ^ 1100
  · exact CkxSmall.cuckoo_ht_x_small w n s hw hn hnw h
  · exact cuckoo_ht_x_large w n s hw hn hnw h

end OblivRAMLib2.CkxMain

end


open OblivRAM OblivHT OblivHT2

theorem solution (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) :=
  OblivRAMLib2.CkxMain.cuckoo_ht_x w n s hw hn hnw
