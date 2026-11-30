-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.BinSearch.tarski_of_star
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:13:13.991087+00:00
-- url     : https://prove2.me/submissions/1b653331-9994-4ee8-b8bd-126b263387c0

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.BinSearchAux

universe u1 u2 u3 u4 u5 u6
variable {ι : Type u1} {κ : Type u2} {α : Type u3} {β : Type u4} {ι' : Type u5} {κ' : Type u6}

/-- sequential composition of decision trees -/
def dbind : DecisionTree ι κ α → (α → DecisionTree ι κ β) → DecisionTree ι κ β
  | .leaf a, g => g a
  | .node i next, g => .node i (fun r => dbind (next r) g)

theorem eval_dbind (T : DecisionTree ι κ α) (g : α → DecisionTree ι κ β) (f : ι → κ) :
    (dbind T g).eval f = (g (T.eval f)).eval f := by
  induction T with
  | leaf a => rfl
  | node i next ih => exact ih (f i)

theorem queries_dbind (T : DecisionTree ι κ α) (g : α → DecisionTree ι κ β) (f : ι → κ) :
    (dbind T g).queries f = T.queries f + (g (T.eval f)).queries f := by
  induction T with
  | leaf a => simp [dbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [dbind, DecisionTree.queries, DecisionTree.eval]
    rw [ih]; ring

/-- simulation of a tree on a translated oracle -/
def dsim (φ : ι' → ι) (ψ : ι' → κ → κ') : DecisionTree ι' κ' α → DecisionTree ι κ α
  | .leaf a => .leaf a
  | .node z next => .node (φ z) (fun r => dsim φ ψ (next (ψ z r)))

theorem eval_dsim (φ : ι' → ι) (ψ : ι' → κ → κ') (T : DecisionTree ι' κ' α) (f : ι → κ) :
    (dsim φ ψ T).eval f = T.eval (fun z => ψ z (f (φ z))) := by
  induction T with
  | leaf a => rfl
  | node z next ih => exact ih _

theorem queries_dsim (φ : ι' → ι) (ψ : ι' → κ → κ') (T : DecisionTree ι' κ' α) (f : ι → κ) :
    (dsim φ ψ T).queries f = T.queries (fun z => ψ z (f (φ z))) := by
  induction T with
  | leaf a => rfl
  | node z next ih =>
    simp only [dsim, DecisionTree.queries]
    rw [ih]

/-! ## one-dimensional binary search -/

/-- binary search on `[a, b]` with fuel `t` -/
def bs (n : ℕ) : ℕ → Fin n → Fin n → DecisionTree (Point n 1) (Point n 1 × Label) (Point n 1)
  | 0, a, _ => .leaf (fun _ => a)
  | t + 1, a, b =>
    .node (fun _ => ⟨((a : ℕ) + b) / 2, by have := a.isLt; have := b.isLt; omega⟩) (fun r =>
      if (r.1 0 : ℕ) = ((a : ℕ) + b) / 2 ∨ (((a : ℕ) + b) / 2 < r.1 0 ∧ r.2 = Label.pos) ∨
          ((r.1 0 : ℕ) < ((a : ℕ) + b) / 2 ∧ r.2 = Label.neg) then
        .leaf (fun _ => ⟨((a : ℕ) + b) / 2, by have := a.isLt; have := b.isLt; omega⟩)
      else if ((a : ℕ) + b) / 2 < r.1 0 then
        bs n t ⟨min (((a : ℕ) + b) / 2 + 1) (n - 1), by have := a.isLt; omega⟩ b
      else bs n t a ⟨((a : ℕ) + b) / 2 - 1, by have := a.isLt; have := b.isLt; omega⟩)

theorem pos_ne_neg : Label.pos ≠ Label.neg := by decide

theorem bs_spec {n : ℕ} (g : Point n 1 → Point n 1 × Label) (hg : Monotone g) :
    ∀ (t : ℕ) (a b : Fin n), a ≤ b → (a : ℕ) ≤ (g (fun _ => a)).1 0 →
      ((g (fun _ => b)).1 0 : ℕ) ≤ b → (b : ℕ) - a + 1 ≤ 2 ^ t →
      IsSolution g ((bs n t a b).eval g) ∧ (bs n t a b).queries g ≤ t := by
  have hc : ∀ a b : Fin n, a ≤ b → (fun _ : Fin 1 => a) ≤ (fun _ : Fin 1 => b) :=
    fun a b h _ => h
  intro t
  induction t with
  | zero =>
    intro a b hab ha hb hL
    have hab' : a = b := by
      apply Fin.ext; rw [Fin.le_def] at hab; simp at hL; omega
    subst hab'
    simp only [bs, DecisionTree.eval, DecisionTree.queries, le_refl, and_true]
    have hfix : (g (fun _ => a)).1 = fun _ => a := by
      funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; apply Fin.ext; omega
    rcases h : (g (fun _ => a)).2 with _ | _
    · right; exact ⟨by rw [hfix], h⟩
    · left; exact ⟨by rw [hfix], h⟩
  | succ t ih =>
    intro a b hab ha hb hL
    rw [Fin.le_def] at hab
    set m : Fin n := ⟨((a : ℕ) + b) / 2, by have := a.isLt; have := b.isLt; omega⟩ with hm
    have hmv : (m : ℕ) = ((a : ℕ) + b) / 2 := rfl
    have ham : a ≤ m := by rw [Fin.le_def, hmv]; omega
    have hmb : m ≤ b := by rw [Fin.le_def, hmv]; omega
    set r := g (fun _ => m) with hr
    have hga : ((g (fun _ => a)).1 0 : ℕ) ≤ r.1 0 := by
      have := (hg (hc a m ham)).1 0; exact this
    have hgb : (r.1 0 : ℕ) ≤ (g (fun _ => b)).1 0 := by
      have := (hg (hc m b hmb)).1 0; exact this
    simp only [bs, DecisionTree.eval, DecisionTree.queries]
    rw [← hr]
    split_ifs with h1 h2
    · refine ⟨?_, by simp [DecisionTree.queries]⟩
      simp only [DecisionTree.eval]
      rcases h1 with h1 | ⟨h1, hl⟩ | ⟨h1, hl⟩
      · have hfix : r.1 = fun _ => m := by
          funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; apply Fin.ext; rw [hmv]; omega
        rcases hlab : r.2 with _ | _
        · right; exact ⟨by rw [← hr, hfix], hlab⟩
        · left; exact ⟨by rw [← hr, hfix], hlab⟩
      · left
        refine ⟨?_, hl⟩
        intro i; obtain rfl : i = 0 := Subsingleton.elim _ _; show (m : ℕ) ≤ (r.1 0 : ℕ); rw [hmv]; omega
      · right
        refine ⟨?_, hl⟩
        intro i; obtain rfl : i = 0 := Subsingleton.elim _ _; show (r.1 0 : ℕ) ≤ (m : ℕ); rw [hmv]; omega
    · -- move right
      set a' : Fin n := ⟨min (((a : ℕ) + b) / 2 + 1) (n - 1), by have := a.isLt; omega⟩
      have ha'v : (a' : ℕ) = (m : ℕ) + 1 := by
        simp only [a', hmv]; have := b.isLt; omega
      have hma' : m ≤ a' := by rw [Fin.le_def]; omega
      have hga' : (r.1 0 : ℕ) ≤ (g (fun _ => a')).1 0 := (hg (hc m a' hma')).1 0
      obtain ⟨h3, h4⟩ := ih a' b (by rw [Fin.le_def]; omega) (by omega) hb
        (by rw [pow_succ] at hL; omega)
      exact ⟨h3, by omega⟩
    · -- move left
      have h1' := h1
      push Not at h1' h2
      obtain ⟨hne, _, hC⟩ := h1'
      have hlt : (r.1 0 : ℕ) < m := by rw [hmv]; omega
      have hpos : r.2 = Label.pos := by
        rcases hlab : r.2 with _ | _
        · exact absurd hlab (hC (by rw [← hmv]; exact hlt))
        · rfl
      set b' : Fin n := ⟨((a : ℕ) + b) / 2 - 1, by have := a.isLt; have := b.isLt; omega⟩
      have hb'v : (b' : ℕ) = (m : ℕ) - 1 := by simp only [b', hmv]
      have hb'm : b' ≤ m := by rw [Fin.le_def]; omega
      have hgb' : ((g (fun _ => b')).1 0 : ℕ) ≤ r.1 0 := (hg (hc b' m hb'm)).1 0
      obtain ⟨h3, h4⟩ := ih a b' (by rw [Fin.le_def]; omega) ha (by omega)
        (by rw [pow_succ] at hL; omega)
      exact ⟨h3, by omega⟩


theorem base_one_aux {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : DecisionTree (Point n 1) (Point n 1 × Label) (Point n 1),
      ∀ g : Point n 1 → Point n 1 × Label, Monotone g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ Nat.log 2 n + 1 := by
  refine ⟨bs n (Nat.log 2 n + 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩, fun g hg => ?_⟩
  apply bs_spec g hg
  · rw [Fin.le_def]; simp
  · simp
  · have := ((g (fun _ => ⟨n - 1, by omega⟩)).1 0).isLt; simp; omega
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    simp; omega

/-! ## Tarski via binary search on coordinates -/

theorem label_le_pos (x : Label) : x ≤ Label.pos := by
  cases x
  · exact le_of_lt Label.neg_lt_pos
  · exact le_rfl

theorem neg_le_label (x : Label) : Label.neg ≤ x := by
  cases x
  · exact le_rfl
  · exact le_of_lt Label.neg_lt_pos

/-- embedding of the `c`-dimensional induced instance into the box `[l,u]` -/
def embed {n k c : ℕ} (l u : Point n k) (m : Fin n) (z : Point n c) : Point n k :=
  fun i => if h : (i : ℕ) < c then max (l i) (min (z ⟨i, h⟩) (u i))
    else if (i : ℕ) = c then m else l i

/-- answer translation for the induced instance -/
def ind {n k c : ℕ} (hc : c < k) (m : Fin n) (y : Point n k) : Point n c × Label :=
  (fun j => y ⟨j, by omega⟩, if (m : ℕ) < y ⟨c, hc⟩ then Label.pos else Label.neg)

theorem embed_mono {n k c : ℕ} (l u : Point n k) (m : Fin n) :
    Monotone (embed (c := c) l u m) := by
  intro z z' h i
  simp only [embed]
  split_ifs with h1
  · exact max_le_max le_rfl (min_le_min_right _ (h _))
  all_goals exact le_rfl

theorem ind_mono {n k c : ℕ} (hc : c < k) (m : Fin n) : Monotone (ind (n := n) hc m) := by
  intro y y' h
  refine ⟨fun j => h _, ?_⟩
  show (if (m : ℕ) < y ⟨c, hc⟩ then Label.pos else Label.neg) ≤
    (if (m : ℕ) < y' ⟨c, hc⟩ then Label.pos else Label.neg)
  have := h ⟨c, hc⟩
  rw [Fin.le_def] at this
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact label_le_pos _
  · exact le_rfl

theorem embed_mem {n k c : ℕ} (hc : c < k) (l u : Point n k) (m : Fin n) (z : Point n c)
    (hlu : l ≤ u) (hlm : l ⟨c, hc⟩ ≤ m) (hmu : m ≤ u ⟨c, hc⟩) :
    l ≤ embed l u m z ∧ embed l u m z ≤ u := by
  constructor
  · intro i
    simp only [embed]
    split_ifs with h1 h2
    · exact le_max_left _ _
    · have : i = ⟨c, hc⟩ := Fin.ext h2
      subst this; exact hlm
    · exact le_rfl
  · intro i
    simp only [embed]
    split_ifs with h1 h2
    · exact max_le (hlu i) (min_le_right _ _)
    · have : i = ⟨c, hc⟩ := Fin.ext h2
      subst this; exact hmu
    · exact hlu i


/-- midpoint of coordinate `c` of the box -/
def mid {n k c : ℕ} (hc : c < k) (l u : Point n k) : Fin n :=
  ⟨((l ⟨c, hc⟩ : ℕ) + u ⟨c, hc⟩) / 2, by
    have := (l ⟨c, hc⟩).isLt; have := (u ⟨c, hc⟩).isLt; omega⟩

/-- binary search on coordinate `c`, then the solver `M` for the remaining coordinates -/
def phase {n k c : ℕ} (hc : c < k) (S : DecisionTree (Point n c) (Point n c × Label) (Point n c))
    (M : Point n k → Point n k → DecisionTree (Point n k) (Point n k) (Point n k)) :
    ℕ → Point n k → Point n k → DecisionTree (Point n k) (Point n k) (Point n k)
  | 0, l, u => M l u
  | t + 1, l, u =>
    if l ⟨c, hc⟩ = u ⟨c, hc⟩ then M l u else
    dbind (dsim (embed l u (mid hc l u)) (fun _ y => ind hc (mid hc l u) y) S)
      (fun z => .node (embed l u (mid hc l u) z) (fun y =>
        if ((mid hc l u : Fin n) : ℕ) < y ⟨c, hc⟩ then phase hc S M t y u else phase hc S M t l y))

theorem phase_spec {n k c : ℕ} (hc : c < k)
    (S : DecisionTree (Point n c) (Point n c × Label) (Point n c))
    (M : Point n k → Point n k → DecisionTree (Point n k) (Point n k) (Point n k))
    (SB R : ℕ)
    (hS : ∀ f' : Point n c → Point n c × Label, Monotone f' →
      IsSolution f' (S.eval f') ∧ S.queries f' ≤ SB)
    (hM : ∀ (l u : Point n k) (f : Point n k → Point n k), Monotone f → l ≤ u → l ≤ f l →
      f u ≤ u → (∀ i : Fin k, c ≤ (i : ℕ) → l i = u i) →
      f ((M l u).eval f) = (M l u).eval f ∧ (M l u).queries f ≤ R)
    (f : Point n k → Point n k) (hf : Monotone f) :
    ∀ (t : ℕ) (l u : Point n k), l ≤ u → l ≤ f l → f u ≤ u →
      (∀ i : Fin k, c < (i : ℕ) → l i = u i) →
      ((u ⟨c, hc⟩ : ℕ) - l ⟨c, hc⟩ + 1 ≤ 2 ^ t) →
      f ((phase hc S M t l u).eval f) = (phase hc S M t l u).eval f ∧
        (phase hc S M t l u).queries f ≤ t * (SB + 1) + R := by
  intro t
  induction t with
  | zero =>
    intro l u hlu hl hu hpin hL
    have hlc := hlu ⟨c, hc⟩
    rw [Fin.le_def] at hlc
    have heq : l ⟨c, hc⟩ = u ⟨c, hc⟩ := Fin.ext (by simp at hL; omega)
    have := hM l u f hf hlu hl hu (by
      intro i hi
      rcases Nat.lt_or_ge c i with h | h
      · exact hpin i h
      · have : i = ⟨c, hc⟩ := Fin.ext (show (i : ℕ) = c by omega)
        subst this; exact heq)
    simpa [phase] using this
  | succ t ih =>
    intro l u hlu hl hu hpin hL
    by_cases heq : l ⟨c, hc⟩ = u ⟨c, hc⟩
    · have := hM l u f hf hlu hl hu (by
        intro i hi
        rcases Nat.lt_or_ge c i with h | h
        · exact hpin i h
        · have : i = ⟨c, hc⟩ := Fin.ext (show (i : ℕ) = c by omega)
          subst this; exact heq)
      simp only [phase, heq, ↓reduceIte]
      exact ⟨this.1, le_trans this.2 (by omega)⟩
    simp only [phase, heq, ↓reduceIte]
    rw [eval_dbind, queries_dbind, eval_dsim, queries_dsim]
    set m := mid hc l u with hm
    have hmv : (m : ℕ) = ((l ⟨c, hc⟩ : ℕ) + u ⟨c, hc⟩) / 2 := rfl
    have hlc := hlu ⟨c, hc⟩
    rw [Fin.le_def] at hlc
    have hlm : l ⟨c, hc⟩ ≤ m := by rw [Fin.le_def, hmv]; omega
    have hmu : m ≤ u ⟨c, hc⟩ := by rw [Fin.le_def, hmv]; omega
    set f' : Point n c → Point n c × Label := fun z => ind hc m (f (embed l u m z)) with hf'
    have hf'm : Monotone f' := (ind_mono hc m).comp (hf.comp (embed_mono l u m))
    obtain ⟨hsol, hq⟩ := hS f' hf'm
    set z := S.eval f' with hz
    simp only [DecisionTree.eval, DecisionTree.queries]
    set x := embed l u m z with hx
    set y := f x with hy
    obtain ⟨hlx, hxu⟩ := embed_mem hc l u m z hlu hlm hmu
    have hly : l ≤ y := le_trans hl (hf hlx)
    have hyu : y ≤ u := le_trans (hf hxu) hu
    have hpy : ∀ i : Fin k, c < (i : ℕ) → y i = l i := fun i hi =>
      le_antisymm (by rw [hpin i hi]; exact hyu i) (hly i)
    have hlab : (f' z).2 = if (m : ℕ) < y ⟨c, hc⟩ then Label.pos else Label.neg := rfl
    have h1 : (f' z).1 = fun j : Fin c => y ⟨j, by have := j.isLt; omega⟩ := rfl
    have hq2 : (t + 1) * (SB + 1) = t * (SB + 1) + (SB + 1) := by ring
    by_cases hpos : (m : ℕ) < y ⟨c, hc⟩
    · simp only [hpos, ↓reduceIte]
      have hzle : z ≤ (f' z).1 := by
        rcases hsol with hs | hs
        · exact hs.1
        · exfalso; have := hs.2; rw [hlab, if_pos hpos] at this; exact absurd this (by decide)
      rw [h1] at hzle
      have hxy : x ≤ y := by
        intro i
        simp only [hx, embed]
        split_ifs with h2 h3
        · exact max_le (hly i) (le_trans (min_le_left _ _) (hzle ⟨i, h2⟩))
        · have : i = ⟨c, hc⟩ := Fin.ext h3
          subst this; rw [Fin.le_def]; omega
        · exact hly i
      obtain ⟨r1, r2⟩ := ih y u hyu (hf hxy) hu
        (fun i hi => by rw [hpy i hi, hpin i hi])
        (by rw [pow_succ] at hL; rw [hmv] at hpos; omega)
      exact ⟨r1, by omega⟩
    · simp only [hpos, ↓reduceIte]
      have hzle : (f' z).1 ≤ z := by
        rcases hsol with hs | hs
        · exfalso; have := hs.2; rw [hlab, if_neg hpos] at this; exact absurd this (by decide)
        · exact hs.1
      rw [h1] at hzle
      have hyx : y ≤ x := by
        intro i
        simp only [hx, embed]
        split_ifs with h2 h3
        · exact le_max_of_le_right (le_min (hzle ⟨i, h2⟩) (hyu i))
        · have : i = ⟨c, hc⟩ := Fin.ext h3
          subst this; rw [Fin.le_def]; omega
        · rw [hpy i (by omega)]
      obtain ⟨r1, r2⟩ := ih l y hly hl (hf hyx)
        (fun i hi => by rw [hpy i hi])
        (by rw [pow_succ] at hL; rw [hmv] at hpos; omega)
      exact ⟨r1, by omega⟩


theorem sub_solver {n k : ℕ} (B : ℕ → ℕ)
    (hB : ∀ d, 1 ≤ d → d < k → ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ f : Point n d → Point n d × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B d) :
    ∀ c, c < k → ∃ S : DecisionTree (Point n c) (Point n c × Label) (Point n c),
      ∀ f' : Point n c → Point n c × Label, Monotone f' →
        IsSolution f' (S.eval f') ∧ S.queries f' ≤ (if c = 0 then 0 else B c) := by
  intro c hc
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    refine ⟨.leaf (fun i => i.elim0), fun f' _ => ⟨?_, by simp [DecisionTree.queries]⟩⟩
    simp only [DecisionTree.eval]
    rcases hlab : (f' (fun i => i.elim0)).2 with _ | _
    · right; exact ⟨fun i => i.elim0, hlab⟩
    · left; exact ⟨fun i => i.elim0, hlab⟩
  · obtain ⟨T, hT⟩ := hB c h hc
    refine ⟨T, fun f' hf' => ?_⟩
    rw [if_neg (by omega)]
    exact hT f' hf'

theorem main_ind {n k : ℕ} (hn : 1 ≤ n) (B : ℕ → ℕ)
    (hB : ∀ d, 1 ≤ d → d < k → ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ f : Point n d → Point n d × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B d) :
    ∀ c, c ≤ k → ∀ l u : Point n k, ∃ T : DecisionTree (Point n k) (Point n k) (Point n k),
      ∀ f : Point n k → Point n k, Monotone f → l ≤ u → l ≤ f l → f u ≤ u →
        (∀ i : Fin k, c ≤ (i : ℕ) → l i = u i) →
        f (T.eval f) = T.eval f ∧
        T.queries f ≤ (Nat.log 2 n + 1) *
          ∑ d ∈ Finset.range c, ((if d = 0 then 0 else B d) + 1) := by
  intro c
  induction c with
  | zero =>
    intro _ l u
    refine ⟨.leaf l, fun f hf hlu hl hu hpin => ⟨?_, by simp [DecisionTree.queries]⟩⟩
    have hlu' : l = u := funext fun i => hpin i (Nat.zero_le _)
    subst hlu'
    exact le_antisymm hu hl
  | succ c ih =>
    intro hck l u
    have hc : c < k := by omega
    choose M hM using ih (by omega)
    obtain ⟨S, hS⟩ := sub_solver B hB c hc
    refine ⟨phase hc S M (Nat.log 2 n + 1) l u, fun f hf hlu hl hu hpin => ?_⟩
    have := phase_spec hc S M (if c = 0 then 0 else B c)
      ((Nat.log 2 n + 1) * ∑ d ∈ Finset.range c, ((if d = 0 then 0 else B d) + 1)) hS
      (fun l u f hf hlu hl hu hpin => hM l u f hf hlu hl hu hpin) f hf
      (Nat.log 2 n + 1) l u hlu hl hu (fun i hi => hpin i (by omega)) (by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
        have := (u ⟨c, hc⟩).isLt
        omega)
    refine ⟨this.1, le_trans this.2 (le_of_eq ?_)⟩
    rw [Finset.sum_range_succ]; ring

end TarskiQuasiFPT.UpperBound.BinSearchAux


open TarskiQuasiFPT.UpperBound in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (B : ℕ → ℕ)
    (hB : ∀ d, 1 ≤ d → d < k → ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ f : Point n d → Point n d × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B d) :
    ∃ T : DecisionTree (Point n k) (Point n k) (Point n k),
      ∀ f : Point n k → Point n k, Monotone f →
        f (T.eval f) = T.eval f ∧
        T.queries f ≤ (Nat.log 2 n + 1) *
          ∑ d ∈ Finset.range k, ((if d = 0 then 0 else B d) + 1) := by
  obtain ⟨T, hT⟩ := TarskiQuasiFPT.UpperBound.BinSearchAux.main_ind hn B hB k le_rfl (fun _ => ⟨0, by omega⟩)
    (fun _ => ⟨n - 1, by omega⟩)
  refine ⟨T, fun f hf => hT f hf ?_ ?_ ?_ ?_⟩
  · intro i; rw [Fin.le_def]; exact Nat.zero_le _
  · intro i; rw [Fin.le_def]; exact Nat.zero_le _
  · intro i; rw [Fin.le_def]; have := (f (fun _ => ⟨n - 1, by omega⟩) i).isLt; simp; omega
  · intro i hi; exact absurd i.isLt (by omega)
