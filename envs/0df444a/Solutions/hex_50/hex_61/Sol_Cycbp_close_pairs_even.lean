-- Prove2me | solution 1 for Cycbp.close_pairs_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:18:41.245987+00:00
-- url     : https://prove2.me/submissions/4726f827-d854-49cb-8495-2f3a23ce8aaa

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem bool_flip {a b t : Bool} (h : a ≠ b) : (b = t ↔ ¬ a = t) := by
  cases a <;> cases b <;> cases t <;> simp_all

theorem bool_eq_iff {a b : Bool} (t : Bool) : a = b ↔ (a = t ↔ b = t) := by
  cases a <;> cases b <;> cases t <;> simp

theorem color_pathFn {c : V → Bool} {R : ℕ → V} {k : ℕ}
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) :
    ∀ i, i < k → (c (R i) = c (R 0) ↔ i % 2 = 0)
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := color_pathFn hRc i (by omega)
    rw [bool_flip (hRc i hi), ih]
    omega

/-- Along an alternating path, two vertices have the same colour iff their positions have the same
parity. -/
theorem same_color_pathFn {c : V → Bool} {R : ℕ → V} {k : ℕ}
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {s t : ℕ} (hs : s < k) (ht : t < k) :
    c (R s) = c (R t) ↔ s % 2 = t % 2 := by
  rw [bool_eq_iff (c (R 0)), color_pathFn hRc s hs, color_pathFn hRc t ht]
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem odd_length_iff_ne {G : SimpleGraph V} (c : G.Coloring Bool) {x y : V} (p : G.Walk x y) :
    Odd p.length ↔ c x ≠ c y := by
  rw [c.odd_length_iff_not_congr p]
  cases c x <;> cases c y <;> simp

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem isPathFn_getVert {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) {k : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ p.length + 1) : IsPathFn G k p.getVert x (p.getVert (k - 1)) :=
  ⟨hk, p.getVert_zero, rfl, fun i hi => p.adj_getVert_succ (by omega), fun i j hi hj e => by
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e⟩

theorem exists_adj_of_walk {G : SimpleGraph V} (S : Finset V) :
    ∀ {a b : V} (_ : G.Walk a b), a ∈ S → b ∉ S → ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a c b hadj p ih =>
    intro ha hb
    by_cases hc : c ∈ S
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hadj⟩

/-- The statement about close pairs in trees that Theorem S' and Corollary C take as input: in every
tree of order at least `k + 1` with a `k`-path, two vertices joined by a tree path with an odd
number `< k - 1` of edges are adjacent after `ρ` rounds of the process on the tree. -/
def ClosePairs.{v} (k ρ : ℕ) : Prop :=
  ∀ (W : Type v) [Fintype W] (T : SimpleGraph W), T.IsTree → k + 1 ≤ Fintype.card W →
    (∃ (R : ℕ → W) (a b : W), IsPathFn T k R a b) → ∀ (x y : W) (p : T.Walk x y), p.IsPath →
      Odd p.length → p.length < k - 1 → (proc k T ρ).Adj x y

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `cyc 0, cyc 1, …, cyc (k-1)` is a `k`-cycle of `F`; `cyc` is extended with period `k`. -/
structure IsCyc (F : SimpleGraph V) (k : ℕ) (cyc : ℕ → V) : Prop where
  adj : ∀ i, F.Adj (cyc i) (cyc (i + 1))
  per : ∀ i, cyc (i + k) = cyc i
  inj : ∀ i j, i ≤ j → j < i + k → cyc i = cyc j → i = j

def fromFn (u : V) (cyc : ℕ → V) (j t : ℕ) : V := if t = 0 then u else cyc (j + (t - 1))

def toFn (u : V) (cyc : ℕ → V) (i k t : ℕ) : V := if t + 1 < k then cyc (i + t) else u

def bridgeFn (u v : V) (cyc : ℕ → V) (a k t : ℕ) : V :=
  if t = 0 then u else if t + 1 < k then cyc (a + (t - 1)) else v

def chordFn (w : V) (cyc : ℕ → V) (u0 g k t : ℕ) : V :=
  if t < g then cyc (u0 + 1 + t) else if t = g then w else cyc (u0 + k - (t - g - 1))

def landFn (A : ℕ → V) (cyc : ℕ → V) (s l t : ℕ) : V :=
  if t ≤ l then A (l - t) else cyc (s + (t - l))

namespace IsCyc

variable {F : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}

theorem mono {F' : SimpleGraph V} (h : IsCyc F k cyc) (hF : F ≤ F') : IsCyc F' k cyc :=
  ⟨fun i => hF (h.adj i), h.per, h.inj⟩

theorem inj2 (h : IsCyc F k cyc) {i j : ℕ} (h1 : i < j + k) (h2 : j < i + k)
    (e : cyc i = cyc j) : i = j := by
  rcases Nat.le_total i j with hij | hij
  · exact h.inj i j hij h2 e
  · exact (h.inj j i hij h1 e.symm).symm

theorem per_mul (h : IsCyc F k cyc) (i : ℕ) : ∀ n, cyc (i + n * k) = cyc i
  | 0 => by simp
  | n + 1 => by rw [Nat.add_one_mul, ← Nat.add_assoc, h.per, per_mul h i n]

theorem mod (h : IsCyc F k cyc) (i : ℕ) : cyc i = cyc (i % k) := by
  have e := h.per_mul (i % k) (i / k)
  rw [Nat.mod_add_div' i k] at e
  exact e

theorem asc (h : IsCyc F k cyc) : ∀ p q, q = p + 1 → F.Adj (cyc p) (cyc q) := by
  rintro p q rfl
  exact h.adj p

theorem desc (h : IsCyc F k cyc) : ∀ p q, p = q + 1 → F.Adj (cyc p) (cyc q) := by
  rintro p q rfl
  exact (h.adj q).symm

/-- `u, cyc j, cyc (j+1), …, cyc (j+k-2)`. -/
theorem path_from (h : IsCyc F k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {j : ℕ}
    (hadj : F.Adj u (cyc j)) : HasKPath F k u (cyc (j + (k - 2))) := by
  have hsp : ∀ q, q = j → F.Adj u (cyc q) := by rintro q rfl; exact hadj
  refine IsPathFn.hasKPath (f := fromFn u cyc j) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold fromFn
    rw [if_pos rfl]
  · unfold fromFn
    rw [if_neg (by omega), show k - 1 - 1 = k - 2 by omega]
  · intro t ht
    unfold fromFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold fromFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `cyc i, cyc (i+1), …, cyc (i+k-2), u`. -/
theorem path_to (h : IsCyc F k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {i : ℕ}
    (hadj : F.Adj u (cyc (i + (k - 2)))) : HasKPath F k (cyc i) u := by
  have hsp : ∀ q, q = i + (k - 2) → F.Adj (cyc q) u := by rintro q rfl; exact hadj.symm
  refine IsPathFn.hasKPath (f := toFn u cyc i k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold toFn
    rw [if_pos (by omega), Nat.add_zero]
  · unfold toFn
    rw [if_neg (by omega)]
  · intro t ht
    unfold toFn
    split_ifs <;>
      first
        | exact hsp _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold toFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `u, cyc a, cyc (a+1), …, cyc (a+k-3), v`. -/
theorem path_bridge (h : IsCyc F k cyc) (hk : 3 ≤ k) {u v : V} (hu : ∀ i, u ≠ cyc i)
    (hv : ∀ i, v ≠ cyc i) (huv : u ≠ v) {a : ℕ} (hua : F.Adj u (cyc a))
    (hva : F.Adj v (cyc (a + (k - 3)))) : HasKPath F k u v := by
  have hsp : ∀ q, q = a → F.Adj u (cyc q) := by rintro q rfl; exact hua
  have hsp' : ∀ q, q = a + (k - 3) → F.Adj (cyc q) v := by rintro q rfl; exact hva.symm
  refine IsPathFn.hasKPath (f := bridgeFn u v cyc a k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold bridgeFn
    rw [if_pos rfl]
  · unfold bridgeFn
    rw [if_neg (by omega), if_neg (by omega)]
  · intro t ht
    unfold bridgeFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact hsp' _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold bridgeFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e huv
        | exact absurd e.symm huv
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | exact absurd e (hv _)
        | exact absurd e.symm (hv _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `cyc (u₀+1), …, cyc (u₀+g), w, cyc (u₀+k), cyc (u₀+k-1), …, cyc (u₀+g+2)`. -/
theorem path_chord (h : IsCyc F k cyc) {w : V} (hw : ∀ i, w ≠ cyc i) {u0 g : ℕ} (hg : 1 ≤ g)
    (hgk : g + 2 ≤ k) (h0 : F.Adj w (cyc u0)) (h1 : F.Adj w (cyc (u0 + g))) :
    HasKPath F k (cyc (u0 + 1)) (cyc (u0 + g + 2)) := by
  have hsp : ∀ q, q = u0 + g → F.Adj (cyc q) w := by rintro q rfl; exact h1.symm
  have hsp' : ∀ q, q = u0 + k → F.Adj w (cyc q) := by
    rintro q rfl
    rw [h.per]
    exact h0
  refine IsPathFn.hasKPath (f := chordFn w cyc u0 g k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold chordFn
    rw [if_pos (by omega), Nat.add_zero]
  · unfold chordFn
    rw [if_neg (by omega), if_neg (by omega),
      show u0 + k - (k - 1 - g - 1) = u0 + g + 2 by omega]
  · intro t ht
    unfold chordFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact hsp' _ (by omega)
        | exact h.asc _ _ (by omega)
        | exact h.desc _ _ (by omega)
  · intro s t hs ht e
    unfold chordFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hw _)
        | exact absurd e.symm (hw _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- Landing: `A l, …, A 1, A 0 = cyc s, cyc (s+1), …, cyc (s+k-1-l)`. -/
theorem path_land (h : IsCyc F k cyc) {A : ℕ → V} {s l : ℕ} (hl : 1 ≤ l) (hlk : l + 1 ≤ k)
    (hA0 : A 0 = cyc s) (hoff : ∀ i, 1 ≤ i → i ≤ l → ∀ m, A i ≠ cyc m)
    (hadj : ∀ i, i < l → F.Adj (A i) (A (i + 1)))
    (hinj : ∀ i j, i ≤ l → j ≤ l → A i = A j → i = j) :
    HasKPath F k (A l) (cyc (s + (k - 1 - l))) := by
  have hdn : ∀ p q, p = q + 1 → p ≤ l → F.Adj (A p) (A q) := by
    rintro p q rfl hp
    exact (hadj q (by omega)).symm
  have hsp : ∀ p q, p = 0 → q = s + 1 → F.Adj (A p) (cyc q) := by
    rintro p q rfl rfl
    rw [hA0]
    exact h.adj s
  refine IsPathFn.hasKPath (f := landFn A cyc s l) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold landFn
    rw [if_pos (Nat.zero_le l), Nat.sub_zero]
  · unfold landFn
    by_cases hc : k - 1 ≤ l
    · rw [if_pos hc, show l - (k - 1) = 0 by omega, hA0, show k - 1 - l = 0 by omega,
        Nat.add_zero]
    · rw [if_neg hc]
  · intro t ht
    unfold landFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hdn _ _ (by omega) (by omega)
        | exact hsp _ _ (by omega) (by omega)
        | exact h.asc _ _ (by omega)
  · intro a b ha hb e
    unfold landFn at e
    split_ifs at e with h1 h2 h2
    · have := hinj _ _ (by omega) (by omega) e
      omega
    · by_cases h3 : l - a = 0
      · rw [h3, hA0] at e
        have := h.inj2 (by omega) (by omega) e
        omega
      · exact absurd e (hoff _ (by omega) (by omega) _)
    · by_cases h3 : l - b = 0
      · rw [h3, hA0] at e
        have := h.inj2 (by omega) (by omega) e
        omega
      · exact absurd e.symm (hoff _ (by omega) (by omega) _)
    · have := h.inj2 (by omega) (by omega) e
      omega

end IsCyc

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Moves

variable {T : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}

theorem IsCyc.at_round (hc : IsCyc (proc k T 1) k cyc) {r : ℕ} (hr : 1 ≤ r) :
    IsCyc (proc k T r) k cyc :=
  hc.mono (proc_mono k T hr)

/-- Two-step, upwards: `u — cyc j` at round `r` gives `u — cyc (j + 2t)` at round `r + t`. -/
theorem ts_up (hc : IsCyc (proc k T 1) k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {r : ℕ}
    (hr : 1 ≤ r) {j : ℕ} (h : (proc k T r).Adj u (cyc j)) :
    ∀ t, (proc k T (r + t)).Adj u (cyc (j + 2 * t))
  | 0 => h
  | t + 1 => by
    have ih := ts_up hc hk hu hr h t
    have hc' := hc.at_round (r := r + t) (by omega)
    have e : cyc (j + 2 * t + 2 + (k - 2)) = cyc (j + 2 * t) := by
      rw [show j + 2 * t + 2 + (k - 2) = j + 2 * t + k by omega, hc.per]
    have hp := hc'.path_to hk hu (i := j + 2 * t + 2) (by rw [e]; exact ih)
    exact (adj_succ_of_hasKPath hp (fun e' => hu _ e'.symm)).symm

/-- Two-step, downwards: `u — cyc (j + 2t)` at round `r` gives `u — cyc j` at round `r + t`. -/
theorem ts_down (hc : IsCyc (proc k T 1) k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ (t j : ℕ), (proc k T r).Adj u (cyc (j + 2 * t)) → (proc k T (r + t)).Adj u (cyc j)
  | 0, _, h => h
  | t + 1, j, h => by
    have ih := ts_down hc hk hu hr t (j + 2)
      (by rw [show j + 2 + 2 * t = j + 2 * (t + 1) by omega]; exact h)
    have hc' := hc.at_round (r := r + t) (by omega)
    have hp := hc'.path_from hk hu ih
    rw [show j + 2 + (k - 2) = j + k by omega, hc.per] at hp
    exact adj_succ_of_hasKPath hp (hu _)

/-- Bridge with difference `+3`. -/
theorem bridge3 (hc : IsCyc (proc k T 1) k cyc) (hk : 3 ≤ k) {u v : V} (hu : ∀ i, u ≠ cyc i)
    (hv : ∀ i, v ≠ cyc i) (huv : u ≠ v) {r : ℕ} (hr : 1 ≤ r) {a : ℕ}
    (hua : (proc k T r).Adj u (cyc a)) (hva : (proc k T r).Adj v (cyc (a + 3))) :
    (proc k T (r + 1)).Adj u v := by
  have hc' := hc.at_round hr
  have e : cyc (a + 3 + (k - 3)) = cyc a := by
    rw [show a + 3 + (k - 3) = a + k by omega, hc.per]
  have hp := hc'.path_bridge hk hv hu (Ne.symm huv) hva (by rw [e]; exact hua)
  exact (adj_succ_of_hasKPath hp (Ne.symm huv)).symm

/-- Case (C), normalised: `x — cyc p`, `y — cyc (p + D)` with `D` odd, `D ≤ k/2`. -/
theorem bridge_core (hc : IsCyc (proc k T 1) k cyc) (hk : 6 ≤ k) {x y : V}
    (hx : ∀ i, x ≠ cyc i) (hy : ∀ i, y ≠ cyc i) (hxy : x ≠ y) {r : ℕ} (hr : 1 ≤ r) {p D : ℕ}
    (hxp : (proc k T r).Adj x (cyc p)) (hyp : (proc k T r).Adj y (cyc (p + D)))
    (hD : D % 2 = 1) (hDk : 2 * D ≤ k) {q : ℕ} (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (r + q + 1)).Adj x y := by
  by_cases hD1 : D = 1
  · subst hD1
    have h1 := ts_up hc (by omega) hy hr hyp 1
    rw [show p + 1 + 2 * 1 = p + 3 by omega] at h1
    exact bridge3 hc (by omega) hx hy hxy (by omega) (proc_mono k T (by omega) hxp)
      (proc_mono k T (by omega) h1)
  · obtain ⟨e, he⟩ : ∃ e, D = 2 * e + 3 := ⟨(D - 3) / 2, by omega⟩
    have h1 := ts_up hc (by omega) hx hr hxp (e - e / 2)
    have h2 := ts_down hc (by omega) hy hr (e / 2) (p + D - 2 * (e / 2))
      (by rw [show p + D - 2 * (e / 2) + 2 * (e / 2) = p + D by omega]; exact hyp)
    rw [show p + D - 2 * (e / 2) = p + 2 * (e - e / 2) + 3 by omega] at h2
    exact bridge3 hc (by omega) hx hy hxy (by omega) (proc_mono k T (by omega) h1)
      (proc_mono k T (by omega) h2)

/-- Case (C): two vertices off the cycle, adjacent to cycle vertices of different parities. -/
theorem evenCaseC (hc : IsCyc (proc k T 1) k cyc) (hk : 6 ≤ k) (hkev : k % 2 = 0) {x y : V}
    (hx : ∀ i, x ≠ cyc i) (hy : ∀ i, y ≠ cyc i) (hxy : x ≠ y) {r : ℕ} (hr : 1 ≤ r) {A B : ℕ}
    (hxA : (proc k T r).Adj x (cyc A)) (hyB : (proc k T r).Adj y (cyc B))
    (hpar : A % 2 ≠ B % 2) {q : ℕ} (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (r + q + 1)).Adj x y := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd A h2k
  have hB := Nat.mod_mod_of_dvd B h2k
  have hAk : A % k < k := Nat.mod_lt _ (by omega)
  have hBk : B % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod A] at hxA
  rw [hc.mod B] at hyB
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = A % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = B % k := ⟨_, rfl⟩
  rw [← hA0] at hxA hA hAk
  rw [← hB0] at hyB hB hBk
  have hxA' : (proc k T r).Adj x (cyc (A0 + k)) := by rw [hc.per]; exact hxA
  have hyB' : (proc k T r).Adj y (cyc (B0 + k)) := by rw [hc.per]; exact hyB
  rcases lt_trichotomy A0 B0 with h | h | h
  · by_cases hD : 2 * (B0 - A0) ≤ k
    · exact bridge_core hc hk hx hy hxy hr hxA
        (by rw [show A0 + (B0 - A0) = B0 by omega]; exact hyB) (by omega) hD hq1 hq
    · exact (bridge_core hc hk hy hx (Ne.symm hxy) hr hyB
        (by rw [show B0 + (A0 + k - B0) = A0 + k by omega]; exact hxA') (by omega) (by omega)
        hq1 hq).symm
  · omega
  · by_cases hD : 2 * (A0 - B0) ≤ k
    · exact (bridge_core hc hk hy hx (Ne.symm hxy) hr hyB
        (by rw [show B0 + (A0 - B0) = A0 by omega]; exact hxA) (by omega) hD hq1 hq).symm
    · exact bridge_core hc hk hx hy hxy hr hxA
        (by rw [show A0 + (B0 + k - A0) = B0 + k by omega]; exact hyB') (by omega) (by omega)
        hq1 hq

/-- Case (B): a vertex off the cycle reaches every cycle vertex of the right parity. -/
theorem evenCaseB (hc : IsCyc (proc k T 1) k cyc) (hk : 4 ≤ k) (hkev : k % 2 = 0) {x : V}
    (hx : ∀ i, x ≠ cyc i) {r : ℕ} (hr : 1 ≤ r) {A a' : ℕ}
    (hxA : (proc k T r).Adj x (cyc A)) (hpar : A % 2 = a' % 2) {m : ℕ} (hm : k / 4 ≤ m) :
    (proc k T (r + m)).Adj x (cyc a') := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd A h2k
  have hB := Nat.mod_mod_of_dvd a' h2k
  have hAk : A % k < k := Nat.mod_lt _ (by omega)
  have hBk : a' % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod A] at hxA
  rw [hc.mod a']
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = A % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = a' % k := ⟨_, rfl⟩
  rw [← hA0] at hxA hA hAk
  rw [← hB0] at hB hBk ⊢
  have hxA' : (proc k T r).Adj x (cyc (A0 + k)) := by rw [hc.per]; exact hxA
  rcases Nat.le_total A0 B0 with h | h
  · by_cases hD : 2 * (B0 - A0) ≤ k
    · have h1 := ts_up hc (by omega) hx hr hxA ((B0 - A0) / 2)
      rw [show A0 + 2 * ((B0 - A0) / 2) = B0 by omega] at h1
      exact proc_mono k T (by omega) h1
    · have h1 := ts_down hc (by omega) hx hr ((A0 + k - B0) / 2) B0
        (by rw [show B0 + 2 * ((A0 + k - B0) / 2) = A0 + k by omega]; exact hxA')
      exact proc_mono k T (by omega) h1
  · by_cases hD : 2 * (A0 - B0) ≤ k
    · have h1 := ts_down hc (by omega) hx hr ((A0 - B0) / 2) B0
        (by rw [show B0 + 2 * ((A0 - B0) / 2) = A0 by omega]; exact hxA)
      exact proc_mono k T (by omega) h1
    · have h1 := ts_up hc (by omega) hx hr hxA ((B0 + k - A0) / 2)
      rw [show A0 + 2 * ((B0 + k - A0) / 2) = B0 + k by omega, hc.per] at h1
      exact proc_mono k T (by omega) h1

/-- Case (A): two cycle vertices of different parities, with the help of a vertex `w` off the
cycle that is adjacent to `cyc s0`. -/
theorem evenCaseA (hc : IsCyc (proc k T 1) k cyc) (hk : 4 ≤ k) (hkev : k % 2 = 0) {w : V}
    (hw : ∀ i, w ≠ cyc i) {r : ℕ} (hr : 1 ≤ r) {s0 : ℕ} (hws : (proc k T r).Adj w (cyc s0))
    {a a' : ℕ} (ha : a % 2 ≠ s0 % 2) (ha' : a' % 2 = s0 % 2) {m : ℕ} (hm : k / 4 ≤ m) :
    (proc k T (r + m + 1)).Adj (cyc a) (cyc a') := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd a h2k
  have hB := Nat.mod_mod_of_dvd a' h2k
  have hAk : a % k < k := Nat.mod_lt _ (by omega)
  have hBk : a' % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod a, hc.mod a']
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = a % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = a' % k := ⟨_, rfl⟩
  rw [← hA0] at hA hAk ⊢
  rw [← hB0] at hB hBk ⊢
  have hcm := hc.at_round (r := r + m) (by omega)
  have hne : cyc A0 ≠ cyc B0 := fun e => by
    have := hc.inj2 (by omega) (by omega) e
    omega
  have hw0 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1)) :=
    evenCaseB hc hk hkev hw hr hws (by omega) hm
  rcases lt_trichotomy A0 B0 with h | h | h
  · by_cases hg : B0 = A0 + 1
    · rw [hg]
      exact proc_mono k T (by omega) (hc.adj A0)
    · have hw1 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1 + (B0 - A0 - 1))) :=
        evenCaseB hc hk hkev hw hr hws (by omega) hm
      have hp := hcm.path_chord hw (u0 := A0 + k - 1) (g := B0 - A0 - 1) (by omega) (by omega)
        hw0 hw1
      rw [show A0 + k - 1 + 1 = A0 + k by omega,
        show A0 + k - 1 + (B0 - A0 - 1) + 2 = B0 + k by omega, hc.per, hc.per] at hp
      exact adj_succ_of_hasKPath hp hne
  · omega
  · by_cases hg : A0 = B0 + k - 1
    · have e : cyc B0 = cyc (A0 + 1) := by
        rw [show A0 + 1 = B0 + k by omega, hc.per]
      rw [e]
      exact proc_mono k T (by omega) (hc.adj A0)
    · have hw1 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1 + (B0 + k - A0 - 1))) :=
        evenCaseB hc hk hkev hw hr hws (by omega) hm
      have hp := hcm.path_chord hw (u0 := A0 + k - 1) (g := B0 + k - A0 - 1) (by omega)
        (by omega) hw0 hw1
      rw [show A0 + k - 1 + 1 = A0 + k by omega,
        show A0 + k - 1 + (B0 + k - A0 - 1) + 2 = B0 + k + k by omega, hc.per, hc.per,
        hc.per] at hp
      exact adj_succ_of_hasKPath hp hne

end Moves

/-- **Theorem E7** in the form used for trees (CT-EVEN, FINDINGS R1.6). -/
theorem adj_of_cycle {T : SimpleGraph V} (c : T.Coloring Bool) {k : ℕ} (hk : 6 ≤ k)
    (heven : Even k) {cyc : ℕ → V} (hc : IsCyc (proc k T 1) k cyc) {w : V}
    (hw : ∀ i, w ≠ cyc i) {s0 : ℕ} (hws : (proc k T 1).Adj w (cyc s0)) {x y : V}
    (hx : (∃ i, x = cyc i) ∨ ((∀ i, x ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj x (cyc A)))
    (hy : (∃ i, y = cyc i) ∨ ((∀ i, y ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj y (cyc A)))
    (hxy : c x ≠ c y) {m q : ℕ} (hm : k / 4 ≤ m) (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (max (m + 2) (q + 3))).Adj x y := by
  have hkev : k % 2 = 0 := Nat.even_iff.mp heven
  have hcol : ∀ r a b, (proc k T r).Adj a b → c a ≠ c b := fun r => proc_coloring heven c r
  have hcc : ∀ i, c (cyc i) ≠ c (cyc (i + 1)) := fun i => hcol 1 _ _ (hc.adj i)
  have hpar : ∀ i j, c (cyc i) = c (cyc j) ↔ i % 2 = j % 2 := fun i j =>
    same_color_pathFn (k := i + j + 1) (fun t _ => hcc t) (by omega) (by omega)
  have hle1 : m + 2 ≤ max (m + 2) (q + 3) := le_max_left _ _
  have hle2 : q + 3 ≤ max (m + 2) (q + 3) := le_max_right _ _
  have bne : ∀ {p q' r' : Bool}, p ≠ q' → q' ≠ r' → p = r' := by
    intro p q' r'
    cases p <;> cases q' <;> cases r' <;> simp
  rcases hx with ⟨a, rfl⟩ | ⟨hxoff, A, hxA⟩ <;> rcases hy with ⟨a', rfl⟩ | ⟨hyoff, B, hyB⟩
  · -- both on the cycle
    have hpa : a % 2 ≠ a' % 2 := fun e => hxy ((hpar a a').mpr e)
    by_cases ha : a % 2 = s0 % 2
    · exact (proc_mono k T (by omega)
        (evenCaseA hc (by omega) hkev hw (le_refl 1) hws (a := a') (a' := a) (by omega) ha hm)).symm
    · exact proc_mono k T (by omega)
        (evenCaseA hc (by omega) hkev hw (le_refl 1) hws (a := a) (a' := a') ha (by omega) hm)
  · -- `x` on the cycle, `y` off
    have h1 : c (cyc B) = c (cyc a) := bne (Ne.symm (hcol 2 _ _ hyB)) (Ne.symm hxy)
    exact (proc_mono k T (by omega)
      (evenCaseB hc (by omega) hkev hyoff (by omega : 1 ≤ 2) hyB ((hpar B a).mp h1) hm)).symm
  · -- `x` off, `y` on the cycle
    have h1 : c (cyc A) = c (cyc a') := bne (Ne.symm (hcol 2 _ _ hxA)) hxy
    exact proc_mono k T (by omega)
      (evenCaseB hc (by omega) hkev hxoff (by omega : 1 ≤ 2) hxA ((hpar A a').mp h1) hm)
  · -- both off the cycle
    have hne : x ≠ y := fun e => hxy (by rw [e])
    have hAB : A % 2 ≠ B % 2 := fun e => by
      have h1 : c (cyc A) = c (cyc B) := (hpar A B).mpr e
      have h2 : c x = c y := by
        have hxA' := hcol 2 _ _ hxA
        have hyB' := hcol 2 _ _ hyB
        revert hxA' hyB' h1
        cases c x <;> cases c y <;> cases c (cyc A) <;> cases c (cyc B) <;> simp
      exact hxy h2
    exact proc_mono k T (by omega)
      (evenCaseC hc hk hkev hxoff hyoff hne (by omega : 1 ≤ 2) hxA hyB hAB hq1 hq)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A walk from `z` to the set `P` of least length; it is a path and meets `P` only at its end. -/
theorem exists_shortest_to {G : SimpleGraph V} (hconn : G.Connected) (P : V → Prop) {v0 : V}
    (hv0 : P v0) (z : V) :
    ∃ (v : V) (Z : G.Walk z v), Z.IsPath ∧ P v ∧ (∀ u ∈ Z.support, P u → u = v) ∧
      ∀ (v' : V) (Z' : G.Walk z v'), P v' → Z.length ≤ Z'.length := by
  classical
  have hex : ∃ n, ∃ (v : V) (Z : G.Walk z v), P v ∧ Z.length = n := by
    obtain ⟨Z, -⟩ := hconn.exists_isPath z v0
    exact ⟨Z.length, v0, Z, hv0, rfl⟩
  obtain ⟨v, Z0, hv, hZ0⟩ := Nat.find_spec hex
  have hmin : ∀ (v' : V) (Z' : G.Walk z v'), P v' → Nat.find hex ≤ Z'.length :=
    fun v' Z' hv' => Nat.find_min' hex ⟨v', Z', hv', rfl⟩
  have hb : Z0.bypass.length ≤ Nat.find hex := le_of_le_of_eq Z0.length_bypass_le_length hZ0
  refine ⟨v, Z0.bypass, Z0.bypass_isPath, hv, fun u hu hPu => ?_,
    fun v' Z' hv' => le_trans hb (hmin v' Z' hv')⟩
  by_contra hne
  have h1 := Walk.length_takeUntil_lt_length hu hne
  have h2 := hmin u (Z0.bypass.takeUntil u hu) hPu
  omega

/-- `z` has a path of length at most `k - 1` to the `k`-path `Wf` that meets it only at its end. -/
def NearPath (T : SimpleGraph V) (k : ℕ) (Wf : ℕ → V) (z : V) : Prop :=
  ∃ (v : V) (Z : T.Walk z v), Z.IsPath ∧ (∃ i, i < k ∧ Wf i = v) ∧
    (∀ u ∈ Z.support, (∃ i, i < k ∧ Wf i = u) → u = v) ∧ Z.length ≤ k - 1

/-- In a connected graph with a `k`-path, two vertices joined by a walk of length at most `k - 1`
are both near some `k`-path. -/
theorem exists_near {T : SimpleGraph V} (hconn : T.Connected) {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → V}
    {a b : V} (hQ : IsPathFn T k Q a b) {x y : V} (p : T.Walk x y) (hp : p.length ≤ k - 1) :
    ∃ (Wf : ℕ → V) (a' b' : V), IsPathFn T k Wf a' b' ∧ NearPath T k Wf x ∧ NearPath T k Wf y := by
  obtain ⟨vx, Zx, hZx, hvx, honx, -⟩ :=
    exists_shortest_to hconn (fun v => ∃ i, i < k ∧ Q i = v) ⟨0, by omega, rfl⟩ x
  obtain ⟨vy, Zy, hZy, hvy, hony, -⟩ :=
    exists_shortest_to hconn (fun v => ∃ i, i < k ∧ Q i = v) ⟨0, by omega, rfl⟩ y
  by_cases hx : k ≤ Zx.length
  · have hW := isPathFn_getVert Zx hZx (k := k) (by omega) (by omega)
    refine ⟨Zx.getVert, x, _, hW, ?_, ?_⟩
    · exact ⟨x, Walk.nil, Walk.IsPath.nil, ⟨0, by omega, Zx.getVert_zero⟩,
        fun u hu _ => by simpa using hu, Nat.zero_le _⟩
    · obtain ⟨v, Z, hZ, hv, hon, hmin⟩ := exists_shortest_to hconn
        (fun v => ∃ i, i < k ∧ Zx.getVert i = v) ⟨0, by omega, rfl⟩ y
      refine ⟨v, Z, hZ, hv, hon, ?_⟩
      have := hmin x p.reverse ⟨0, by omega, Zx.getVert_zero⟩
      rw [Walk.length_reverse] at this
      omega
  by_cases hy : k ≤ Zy.length
  · have hW := isPathFn_getVert Zy hZy (k := k) (by omega) (by omega)
    refine ⟨Zy.getVert, y, _, hW, ?_, ?_⟩
    · obtain ⟨v, Z, hZ, hv, hon, hmin⟩ := exists_shortest_to hconn
        (fun v => ∃ i, i < k ∧ Zy.getVert i = v) ⟨0, by omega, rfl⟩ x
      refine ⟨v, Z, hZ, hv, hon, ?_⟩
      have := hmin y p ⟨0, by omega, Zy.getVert_zero⟩
      omega
    · exact ⟨y, Walk.nil, Walk.IsPath.nil, ⟨0, by omega, Zy.getVert_zero⟩,
        fun u hu _ => by simpa using hu, Nat.zero_le _⟩
  · exact ⟨Q, a, b, hQ, ⟨vx, Zx, hZx, hvx, honx, by omega⟩, ⟨vy, Zy, hZy, hvy, hony, by omega⟩⟩

/-- After one round a `k`-path closes to a `k`-cycle. -/
theorem isCyc_of_pathFn {T : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {Wf : ℕ → V} {a b : V}
    (hW : IsPathFn T k Wf a b) : IsCyc (proc k T 1) k (fun i => Wf (i % k)) := by
  have hclose : (proc k T 1).Adj (Wf (k - 1)) (Wf 0) := by
    have h1 : proc k T 1 = step k T := proc_succ k T 0
    rw [h1]
    refine Or.inr ⟨fun e => ?_, (IsPathFn.hasKPath ⟨hW.pos, rfl, rfl, hW.adj, hW.inj⟩).symm⟩
    have := hW.inj _ _ (by omega) (by omega) e
    omega
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij hjk e => ?_⟩
  · show (proc k T 1).Adj (Wf (i % k)) (Wf ((i + 1) % k))
    have hlt : i % k < k := Nat.mod_lt _ (by omega)
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod i 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
    by_cases hr : i % k + 1 < k
    · rw [h1, Nat.mod_eq_of_lt hr]
      exact le_proc k T 1 (hW.adj _ hr)
    · have e1 : i % k + 1 = k := by omega
      rw [h1, e1, Nat.mod_self, show i % k = k - 1 by omega]
      exact hclose
  · show Wf ((i + k) % k) = Wf (i % k)
    rw [Nat.add_mod_right]
  · have e' : Wf (i % k) = Wf (j % k) := e
    have e1 : i % k = j % k :=
      hW.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e'
    have e2 : (j - i) % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq e1.symm
    have e3 : (j - i) % k = j - i := Nat.mod_eq_of_lt (by omega)
    omega

/-- Landing along a shortest path to the cycle. -/
theorem adj_two_of_near {T : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}
    (hc : IsCyc (proc k T 1) k cyc) {z v : V} (Z : T.Walk z v) (hZ : Z.IsPath) {s : ℕ}
    (hv : v = cyc s) (honly : ∀ u ∈ Z.support, (∃ i, u = cyc i) → u = v) (hl1 : 1 ≤ Z.length)
    (hlk : Z.length + 1 ≤ k) : (∀ i, z ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj z (cyc A) := by
  have hinj := hZ.getVert_injOn
  have hend : ∀ n, n ≤ Z.length → Z.getVert n = v → n = Z.length := fun n hn e =>
    hinj (show n ≤ Z.length from hn) (show Z.length ≤ Z.length from le_refl _)
      (by rw [e, Z.getVert_length])
  have hoff : ∀ i, z ≠ cyc i := fun i e => by
    have h1 := honly z Z.start_mem_support ⟨i, e⟩
    have h2 := hend 0 (Nat.zero_le _) (by rw [Z.getVert_zero]; exact h1)
    omega
  refine ⟨hoff, s + (k - 1 - Z.length), ?_⟩
  have hp := hc.path_land (A := fun i => Z.getVert (Z.length - i)) (s := s) (l := Z.length) hl1
    hlk
    (by show Z.getVert (Z.length - 0) = cyc s; rw [Nat.sub_zero, Z.getVert_length]; exact hv)
    (fun i hi hil m e => by
      have h1 := honly _ (Z.getVert_mem_support (Z.length - i)) ⟨m, e⟩
      have h2 := hend _ (Nat.sub_le _ _) h1
      omega)
    (fun i hi => by
      have h1 := Z.adj_getVert_succ (i := Z.length - (i + 1)) (by omega)
      rw [show Z.length - (i + 1) + 1 = Z.length - i by omega] at h1
      exact le_proc k T 1 h1.symm)
    (fun i j hi hj e => by
      have h1 := hinj (show Z.length - i ≤ Z.length from Nat.sub_le _ _)
        (show Z.length - j ≤ Z.length from Nat.sub_le _ _) e
      omega)
  have hp' : HasKPath (proc k T 1) k z (cyc (s + (k - 1 - Z.length))) := by
    have e0 : Z.getVert (Z.length - Z.length) = z := by rw [Nat.sub_self, Z.getVert_zero]
    rw [e0] at hp
    exact hp
  exact adj_succ_of_hasKPath hp' (hoff _)

theorem near_cases {T : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {Wf : ℕ → V}
    (hc : IsCyc (proc k T 1) k (fun i => Wf (i % k))) {z : V} (hz : NearPath T k Wf z) :
    (∃ i, z = (fun i => Wf (i % k)) i) ∨
      ((∀ i, z ≠ (fun i => Wf (i % k)) i) ∧ ∃ A, (proc k T 2).Adj z ((fun i => Wf (i % k)) A)) := by
  obtain ⟨v, Z, hZ, ⟨i0, hi0, hv⟩, honly, hlen⟩ := hz
  have hv' : v = (fun i => Wf (i % k)) i0 := by
    show v = Wf (i0 % k)
    rw [Nat.mod_eq_of_lt hi0]
    exact hv.symm
  by_cases h0 : Z.length = 0
  · exact Or.inl ⟨i0, (Walk.eq_of_length_eq_zero h0).trans hv'⟩
  · exact Or.inr (adj_two_of_near hc Z hZ hv'
      (fun u hu ⟨i, hi⟩ => honly u hu ⟨i % k, Nat.mod_lt _ (by omega), hi.symm⟩) (by omega)
      (by omega))

/-- In a connected graph of order `≥ k + 1`, some vertex off a given `k`-path is adjacent to it. -/
theorem exists_off_adj [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) {k : ℕ}
    {Wf : ℕ → V} {a b : V} (hW : IsPathFn T k Wf a b) (hcard : k + 1 ≤ Fintype.card V) :
    ∃ (w : V) (i : ℕ), i < k ∧ (∀ j, j < k → w ≠ Wf j) ∧ T.Adj w (Wf i) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = (Finset.range k).image Wf := ⟨_, rfl⟩
  have hScard : S.card ≤ k := by
    rw [hS]
    exact Finset.card_image_le.trans_eq (Finset.card_range k)
  have hmem : ∀ j, j < k → Wf j ∈ S := fun j hj => by
    rw [hS]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ S := by
    by_contra hall
    have hall' : ∀ v, v ∈ S := fun v => by
      by_contra hv
      exact hall ⟨v, hv⟩
    have hu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall'
    rw [hu, Finset.card_univ] at hScard
    omega
  obtain ⟨p0, -⟩ := hconn.exists_isPath (Wf 0) v0
  obtain ⟨u1, hu1, v1, hv1, hadj⟩ := exists_adj_of_walk S p0 (hmem 0 hW.pos) hv0
  rw [hS] at hu1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu1
  exact ⟨v1, i, Finset.mem_range.mp hi, fun j hj e => hv1 (e ▸ hmem j hj), hadj.symm⟩

/-- **Close pairs** (CT-EVEN, FINDINGS R1.6: Lemma E8, Theorem E7, first case of Theorem E10). -/
theorem closePairs_even {k : ℕ} (hk : 6 ≤ k) (heven : Even k) :
    ClosePairs.{u} k (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3)) := by
  intro W _ T hT hcard hpath x y p _ hodd hlen
  obtain ⟨Q, a, b, hQ⟩ := hpath
  obtain ⟨c2⟩ := hT.colorable_two
  let c : T.Coloring Bool := T.recolorOfEquiv finTwoEquiv c2
  have hxy : c x ≠ c y := (odd_length_iff_ne c p).mp hodd
  obtain ⟨Wf, a', b', hW, hnx, hny⟩ := exists_near hT.connected (by omega) hQ p (by omega)
  have hc := isCyc_of_pathFn (by omega) hW
  obtain ⟨w, i0, hi0, hwoff, hwadj⟩ := exists_off_adj hT.connected hW hcard
  have hw : ∀ i, w ≠ (fun i => Wf (i % k)) i := fun i => hwoff _ (Nat.mod_lt _ (by omega))
  have hws : (proc k T 1).Adj w ((fun i => Wf (i % k)) i0) := by
    show (proc k T 1).Adj w (Wf (i0 % k))
    rw [Nat.mod_eq_of_lt hi0]
    exact le_proc k T 1 hwadj
  exact adj_of_cycle c hk heven hc hw hws (near_cases (by omega) hc hnx)
    (near_cases (by omega) hc hny) hxy (le_refl _) (by omega) (by omega)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Close pairs in trees.** Let `k ≥ 6` be even and `T` a tree with at least `k + 1` vertices that
contains a `k`-path. If `x` and `y` are joined in `T` by a path with an odd number of edges, fewer
than `k - 1`, then `xy` is an edge of `T_κ`, `κ = max(⌊k/4⌋ + 2, ⌈⌊k/4⌋/2⌉ + 3)`. -/
theorem solution [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn T k R a b) {x y : V} (p : T.Walk x y) (hp : p.IsPath) (hodd : Odd p.length)
    (hlen : p.length < k - 1) :
    (proc k T (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3))).Adj x y :=
  closePairs_even hk heven V T hT hcard ⟨R, a, b, hR⟩ x y p hp hodd hlen
