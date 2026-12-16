-- Prove2me | solution 1 for KissingNumber.CycleFibers.long_cycle_marks_41
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-16T19:50:07.479483+00:00
-- url     : https://prove2.me/submissions/0e69fb62-fd5e-49db-89a1-d98e784b1dd9

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

-- CycleExtension

namespace KissingNumber.CycleFibers

/-- The sum of three signed path displacements is a multiple of the odd
cycle length. Parity and a strict perimeter bound make it zero. -/
lemma zero_turn {g t : ℤ} (hg : 0 < g) (odd : g % 2 = 1)
    (div : g ∣ t) (even : t % 2 = 0) (lo : -(2*g) < t) (hi : t < 2*g) :
    t = 0 := by
  obtain ⟨k,rfl⟩ := div
  have ke : k % 2 = 0 := by
    rw [Int.mul_emod, odd, one_mul, Int.emod_emod] at even
    exact even
  have kl : -2 < k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hg.le
    linarith
  have kh : k < 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hg.le
    linarith
  rw [show k = 0 by omega, mul_zero]

/-- Realize compatible leaf-to-leaf displacements by integer labels. -/
theorem lift_leaves {A : Type} (o : A) (g : ℤ) (hg : 0 < g) (odd : g % 2 = 1)
    (label : A → ℤ) (d : A → A → ℤ)
    (res : ∀ a b, g ∣ d a b - (label b - label a))
    (par : ∀ a b, (d o a + d a b - d o b) % 2 = 0)
    (perim : ∀ a b, |d o a| + |d a b| + |d o b| < 2*g) :
    ∃ p : A → ℤ, (∀ a, g ∣ p a - label a) ∧ ∀ a b, p b - p a = d a b := by
  refine ⟨fun a => label o + d o a, ?_, ?_⟩
  · intro a
    convert res o a using 1
    ring
  intro a b
  have hd : g ∣ d o a + d a b - d o b := by
    obtain ⟨i,hi⟩ := res o a
    obtain ⟨j,hj⟩ := res a b
    obtain ⟨k,hk⟩ := res o b
    refine ⟨i+j-k, ?_⟩
    linarith
  have h := perim a b
  have hh := zero_turn hg odd hd (par a b)
    (by linarith [neg_le_abs (d o a),neg_le_abs (d a b),le_abs_self (d o b)])
    (by linarith [le_abs_self (d o a),le_abs_self (d a b),neg_le_abs (d o b)])
  dsimp
  omega

/-- The minimum of the distance cones agrees with the boundary labels.
If the cones at each vertex agree in parity and change by one along
each edge, the minimum also changes by exactly one. -/
theorem extend_leaves {A V : Type} [Fintype A] [Nonempty A]
    (E : V → V → Prop) (leaf : A → V) (p : A → ℤ) (dist : A → V → ℤ)
    (self : ∀ a, dist a (leaf a) = 0)
    (bound : ∀ a b, p b - p a ≤ dist a (leaf b))
    (step : ∀ a x y, E x y → dist a y = dist a x + 1 ∨ dist a x = dist a y + 1)
    (parity : ∀ a b x, (p a + dist a x) % 2 = (p b + dist b x) % 2) :
    ∃ F : V → ℤ, (∀ a, F (leaf a) = p a) ∧
      ∀ x y, E x y → F y = F x + 1 ∨ F x = F y + 1 := by
  have small (x : V) : ∃ a : A, ∀ b : A, p a + dist a x ≤ p b + dist b x := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
      (fun a => p a + dist a x) ⟨Classical.arbitrary A, Finset.mem_univ _⟩
    exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩
  let m := fun x => Classical.choose (small x)
  have hm (x : V) (b : A) : p (m x) + dist (m x) x ≤ p b + dist b x :=
    Classical.choose_spec (small x) b
  refine ⟨fun x => p (m x) + dist (m x) x, ?_, ?_⟩
  · intro a
    have := hm (leaf a) a
    have := self a
    have := bound (m (leaf a)) a
    dsimp
    omega
  intro x y h
  have := hm x (m y)
  have := hm y (m x)
  have := step (m x) x y h
  have := step (m y) x y h
  have := parity (m x) (m y) x
  dsimp
  omega

/-- The forward arc has length r and the backward arc has length g-r.
If an arc and the path have opposite parity, together they have length
at least the odd girth. Choose the arc of the same parity as the path. -/
lemma arc_bound {g r L : ℤ} (odd : g % 2 = 1) (hr : 0 ≤ r) (hrg : r < g)
    (fwd : (L+r) % 2 = 1 → g ≤ L+r)
    (bwd : (L+(g-r)) % 2 = 1 → g ≤ L+(g-r)) :
    ∃ t : ℤ, g ∣ t-r ∧ |t| ≤ L ∧ t % 2 = L % 2 := by
  by_cases h : r % 2 = L % 2
  · refine ⟨r, by simp, ?_, h⟩
    rw [abs_of_nonneg hr]
    omega
  · refine ⟨r-g, ⟨-1, by ring⟩, ?_, ?_⟩
    · rw [abs_of_neg (by omega : r-g < 0)]
      omega
    · omega

/-- Conditional extension from the leaf metric of a bipartite component.
The hypotheses use arc lengths and distances only, with no assumed
integer lift and no compatibility assumption on signed displacements. -/
theorem leaf_metric_extension {A V : Type} [Fintype A] [Nonempty A]
    (o : A) (g : ℤ) (hg : 0 < g) (odd : g % 2 = 1)
    (E : V → V → Prop) (leaf : A → V) (label : A → ℤ)
    (dist : A → V → ℤ) (arc : A → A → ℤ)
    (self : ∀ a, dist a (leaf a) = 0)
    (step : ∀ a x y, E x y → dist a y = dist a x + 1 ∨ dist a x = dist a y + 1)
    (color : ∀ a x, (dist o (leaf a) + dist a x) % 2 = dist o x % 2)
    (perim : ∀ a b, dist o (leaf a) + dist a (leaf b) + dist o (leaf b) < 2*g)
    (range_arc : ∀ a b, 0 ≤ arc a b ∧ arc a b < g)
    (res : ∀ a b, g ∣ arc a b - (label b - label a))
    (fwd : ∀ a b, (dist a (leaf b) + arc a b) % 2 = 1 →
      g ≤ dist a (leaf b) + arc a b)
    (bwd : ∀ a b, (dist a (leaf b) + (g-arc a b)) % 2 = 1 →
      g ≤ dist a (leaf b) + (g-arc a b)) :
    ∃ F : V → ℤ, (∀ a, g ∣ F (leaf a) - label a) ∧
      ∀ x y, E x y → F y = F x + 1 ∨ F x = F y + 1 := by
  have ex (a b : A) := arc_bound odd (range_arc a b).1 (range_arc a b).2 (fwd a b) (bwd a b)
  let d := fun a b => Classical.choose (ex a b)
  have spec (a b : A) : g ∣ d a b - arc a b ∧ |d a b| ≤ dist a (leaf b) ∧
      d a b % 2 = dist a (leaf b) % 2 := Classical.choose_spec (ex a b)
  have mod_d (a b : A) : g ∣ d a b - (label b - label a) := by
    obtain ⟨i,hi⟩ := (spec a b).1
    obtain ⟨j,hj⟩ := res a b
    exact ⟨i+j, by linarith⟩
  have par (a b : A) : (d o a + d a b - d o b) % 2 = 0 := by
    have := color a (leaf b)
    have := (spec o a).2.2
    have := (spec a b).2.2
    have := (spec o b).2.2
    omega
  have small (a b : A) : |d o a| + |d a b| + |d o b| < 2*g := by
    linarith only [(spec o a).2.1,(spec a b).2.1,(spec o b).2.1,perim a b]
  obtain ⟨p,hp,hd⟩ := lift_leaves o g hg odd label d mod_d par small
  have bound (a b : A) : p b - p a ≤ dist a (leaf b) := by
    rw [hd]
    exact (le_abs_self _).trans (spec a b).2.1
  have same (a b : A) (x : V) : (p a + dist a x) % 2 = (p b + dist b x) % 2 := by
    have := hd o a
    have := hd o b
    have := (spec o a).2.2
    have := (spec o b).2.2
    have := color a x
    have := color b x
    omega
  obtain ⟨F,hF,hstep⟩ := extend_leaves E leaf p dist self bound step same
  exact ⟨F, fun a => by rw [hF]; exact hp a, hstep⟩

end KissingNumber.CycleFibers

-- CyclePerimeter

namespace KissingNumber.CycleFibers

/-- A geodesic from a to b has d(a,b)+1 vertices. A segment from c
of length less than (d(a,c)+d(b,c)-d(a,b))/2 cannot meet it. -/
theorem path_count {V : Type} [Fintype V] (d : V → V → ℕ)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (sym : ∀ x y, d x y = d y x)
    (geod : ∀ a b, ∀ i : Fin (d a b + 1), ∃ v, d a v = i.val ∧ d a v + d v b = d a b)
    (a b c : V) :
    d a b + d a c + d b c + 2 ≤ 2 * Fintype.card V := by
  classical
  let t := (d a c + d b c + 1 - d a b) / 2
  have ht : t ≤ d c a + 1 := by
    have := tri b a c
    rw [sym b a] at this
    unfold t
    rw [sym c a]
    omega
  let f := fun i : Fin (d a b + 1) => Classical.choose (geod a b i)
  let g := fun i : Fin t => Classical.choose (geod c a (Fin.castLE ht i))
  have hf (i : Fin (d a b + 1)) : d a (f i) = i.val ∧ d a (f i) + d (f i) b = d a b :=
    Classical.choose_spec (geod a b i)
  have hg (i : Fin t) : d c (g i) = i.val :=
    (Classical.choose_spec (geod c a (Fin.castLE ht i))).1
  have hfi : Function.Injective f := by
    intro i j e
    apply Fin.ext
    rw [← (hf i).1, ← (hf j).1, e]
  have hgi : Function.Injective g := by
    intro i j e
    apply Fin.ext
    rw [← hg i, ← hg j, e]
  have sep : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw
    have h := hg j
    rw [e, sym c (f i)] at h
    have ha := tri a (f i) c
    have hb := tri b (f i) c
    rw [sym b (f i)] at hb
    have := (hf i).2
    have hj := j.isLt
    unfold t at hj
    omega
  have card := Finset.card_le_univ ((Finset.univ.image f) ∪ (Finset.univ.image g))
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ hfi,
      Finset.card_image_of_injective _ hgi] at card
  simp only [Finset.card_univ, Fintype.card_fin] at card
  unfold t at card
  have := tri a c b
  rw [sym c b] at this
  omega
end KissingNumber.CycleFibers

-- ComponentMap

namespace KissingNumber.CycleFibers

/-- Attach a leaf to each boundary incidence. A geodesic metric on the
outside component, together with parity and the odd girth inequalities
for arcs of the cycle, suffices for a homomorphism extending its labels. -/
theorem component_map {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    (o : A) (g : ℤ) (hg : 23 ≤ g) (odd : g % 2 = 1)
    (size : (Fintype.card V : ℤ) + g ≤ 41)
    (E : V → V → Prop) (atV : A → V) (label : A → ℤ)
    (d : V → V → ℕ) (arc : A → A → ℤ)
    (self : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (sym : ∀ x y, d x y = d y x)
    (geod : ∀ a b, ∀ i : Fin (d a b + 1), ∃ v, d a v = i.val ∧ d a v + d v b = d a b)
    (step : ∀ a x y, E x y → d a y = d a x + 1 ∨ d a x = d a y + 1)
    (color : ∀ a b x, (d a b + d b x) % 2 = d a x % 2)
    (range_arc : ∀ a b, 0 ≤ arc a b ∧ arc a b < g)
    (res : ∀ a b, g ∣ arc a b - (label b - label a))
    (fwd : ∀ a b, ((d (atV a) (atV b) : ℤ) + 2 + arc a b) % 2 = 1 →
      g ≤ (d (atV a) (atV b) : ℤ) + 2 + arc a b)
    (bwd : ∀ a b, ((d (atV a) (atV b) : ℤ) + 2 + (g-arc a b)) % 2 = 1 →
      g ≤ (d (atV a) (atV b) : ℤ) + 2 + (g-arc a b)) :
    ∃ F : V → ℤ, (∀ x y, E x y → F y = F x + 1 ∨ F x = F y + 1) ∧
      ∀ a, g ∣ F (atV a) - label a - 1 ∨ g ∣ F (atV a) - label a + 1 := by
  classical
  let L (a b : A) : ℤ := (d (atV a) (atV b) : ℤ) + 2
  have ex (a b : A) := arc_bound odd (range_arc a b).1 (range_arc a b).2 (fwd a b) (bwd a b)
  let t := fun a b => Classical.choose (ex a b)
  have spec (a b : A) : g ∣ t a b - arc a b ∧ |t a b| ≤ L a b ∧
      t a b % 2 = L a b % 2 := Classical.choose_spec (ex a b)
  have mod_t (a b : A) : g ∣ t a b - (label b - label a) := by
    obtain ⟨i,hi⟩ := (spec a b).1
    obtain ⟨j,hj⟩ := res a b
    exact ⟨i+j, by linarith⟩
  have par (a b : A) : (t o a + t a b - t o b) % 2 = 0 := by
    have := color (atV o) (atV a) (atV b)
    have := (spec o a).2.2
    have := (spec a b).2.2
    have := (spec o b).2.2
    unfold L at *
    omega
  have small (a b : A) : |t o a| + |t a b| + |t o b| < 2*g := by
    have := path_count d tri sym geod (atV o) (atV a) (atV b)
    have := (spec o a).2.1
    have := (spec a b).2.1
    have := (spec o b).2.1
    unfold L at *
    omega
  obtain ⟨p,hp,hd⟩ := lift_leaves o g (by omega) odd label t mod_t par small
  let C (a : A) (x : V) := p a + (d (atV a) x : ℤ) + 1
  have minC (x : V) : ∃ a, ∀ b, C a x ≤ C b x := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
      (fun a => C a x) ⟨o,Finset.mem_univ _⟩
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  let m := fun x => Classical.choose (minC x)
  have hm (x : V) (a : A) : C (m x) x ≤ C a x := Classical.choose_spec (minC x) a
  have same (a b : A) (x : V) : (p a + (d (atV a) x : ℤ)) % 2 =
      (p b + (d (atV b) x : ℤ)) % 2 := by
    have := hd a b
    have := (spec a b).2.2
    have := color (atV a) (atV b) x
    unfold L at *
    omega
  refine ⟨fun x => C (m x) x, ?_, ?_⟩
  · intro x y h
    change C (m y) y = C (m x) x + 1 ∨ C (m x) x = C (m y) y + 1
    have := hm y (m x)
    have := hm x (m y)
    have := step (atV (m x)) x y h
    have := step (atV (m y)) x y h
    have := same (m x) (m y) x
    unfold C at *
    omega
  intro a
  change g ∣ C (m (atV a)) (atV a) - label a - 1 ∨ g ∣ C (m (atV a)) (atV a) - label a + 1
  have hb : C (m (atV a)) (atV a) = p a + 1 ∨ C (m (atV a)) (atV a) = p a - 1 := by
    have := hm (atV a) a
    have := same (m (atV a)) a (atV a)
    have := self (atV a)
    have := hd (m (atV a)) a
    have := (le_abs_self _).trans (spec (m (atV a)) a).2.1
    unfold C L at *
    omega
  rcases hb with h|h
  · left
    rw [h,show p a + 1 - label a - 1 = p a - label a by ring]
    exact hp a
  · right
    rw [h,show p a - 1 - label a + 1 = p a - label a by ring]
    exact hp a

end KissingNumber.CycleFibers

-- OddComponent

namespace KissingNumber.CycleFibers
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem geodesic_vertices (hc : G.Connected) (a b : V) (i : Fin (G.dist a b + 1)) :
    ∃ v, G.dist a v = i.val ∧ G.dist a v + G.dist v b = G.dist a b := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  refine ⟨p.getVert i.val, ?_⟩
  have h := G.dist_le (p.take i.val)
  have k := G.dist_le (p.drop i.val)
  rw [Walk.take_length,hp,inf_eq_left.mpr (by omega)] at h
  rw [Walk.drop_length,hp] at k
  have t : G.dist a b ≤ G.dist a (p.getVert i.val) + G.dist (p.getVert i.val) b :=
    hc.dist_triangle
  omega

/-- A shortest pair of equal-length geodesics to adjacent vertices
can have no common vertex after their start. -/
lemma equal_layer_count [Fintype V] (hc : G.Connected) (a x y : V)
    (eq : G.dist a x = G.dist a y)
    (minimal : ∀ b, G.dist b x = G.dist b y → G.dist a x ≤ G.dist b x) :
    2 * G.dist a x + 1 ≤ Fintype.card V := by
  classical
  let n := G.dist a x
  let f := fun i : Fin (n+1) => Classical.choose (geodesic_vertices hc a x i)
  let g := fun j : Fin n => Classical.choose
    (geodesic_vertices hc a y ⟨j.val+1,by unfold n at *; omega⟩)
  have hf (i : Fin (n+1)) : G.dist a (f i) = i.val ∧
      G.dist a (f i) + G.dist (f i) x = G.dist a x :=
    Classical.choose_spec (geodesic_vertices hc a x i)
  have hg (j : Fin n) : G.dist a (g j) = j.val + 1 ∧
      G.dist a (g j) + G.dist (g j) y = G.dist a y :=
    Classical.choose_spec (geodesic_vertices hc a y ⟨j.val+1,by unfold n at *; omega⟩)
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    rw [← (hf i).1, ← (hf j).1,h]
  have hgi : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have := (hg i).1
    rw [h] at this
    have := (hg j).1
    omega
  have sep : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw
    have hj := hg j
    rw [e] at hj
    have := hf i
    have := minimal (f i) (by omega)
    omega
  have card := Finset.card_le_univ ((Finset.univ.image f) ∪ (Finset.univ.image g))
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ hfi,
      Finset.card_image_of_injective _ hgi] at card
  simp only [Finset.card_univ, Fintype.card_fin] at card
  unfold n at card
  omega

theorem dist_step [Fintype V] (hc : G.Connected)
    (noOdd : ∀ a : V, ∀ p : G.Walk a a, p.length % 2 = 1 → Fintype.card V < p.length)
    (a x y : V) (adj : G.Adj x y) :
    G.dist a y = G.dist a x + 1 ∨ G.dist a x = G.dist a y + 1 := by
  classical
  have ne : G.dist a x ≠ G.dist a y := by
    intro e
    let A := Finset.univ.filter fun b => G.dist b x = G.dist b y
    obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image A (fun v => G.dist v x)
      ⟨a, by simp [A,e]⟩
    have he := (Finset.mem_filter.mp hb).2
    have small := equal_layer_count hc b x y he
      (fun z hz => hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist b x
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist b y
    have h := noOdd b (p.append (Walk.cons adj q.reverse))
    rw [Walk.length_append, Walk.length_cons, Walk.length_reverse,hp,hq] at h
    omega
  have h1 : G.dist a y ≤ G.dist a x + G.dist x y := hc.dist_triangle
  have h2 : G.dist a x ≤ G.dist a y + G.dist y x := hc.dist_triangle
  rw [dist_eq_one_iff_adj.mpr adj] at h1
  rw [dist_eq_one_iff_adj.mpr adj.symm] at h2
  omega

theorem walk_parity (step : ∀ a x y, G.Adj x y →
    G.dist a y = G.dist a x + 1 ∨ G.dist a x = G.dist a y + 1)
    (a : V) {x y : V} (p : G.Walk x y) :
    (G.dist a x + p.length) % 2 = G.dist a y % 2 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := step a _ _ h
    rw [Walk.length_cons]
    omega

end KissingNumber.CycleFibers

-- CycleBoundary

namespace KissingNumber.CycleFibers
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Walk along consecutive entries of an integer-indexed cycle. -/
lemma cycle_segment (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1)))
    (i : ℤ) (n : ℕ) : ∃ p : H.Walk (c i) (c (i+n)), p.length = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    rw [Int.natCast_succ, ← add_assoc]
    exact ⟨p.concat (adj _), by simp [Walk.concat,hp]⟩

/-- Both arcs from a to b are walks of the indicated lengths. -/
lemma cycle_arcs (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1)))
    (g : ℤ) (period : ∀ i, c (i+g) = c i)
    (a b : ℤ) (ha : 0 ≤ a ∧ a < g) (hb : 0 ≤ b ∧ b < g) :
    ∃ r : ℤ, (0 ≤ r ∧ r < g) ∧ g ∣ r - (b-a) ∧
      (∃ p : H.Walk (c a) (c b), (p.length : ℤ) = r) ∧
      (∃ p : H.Walk (c a) (c b), (p.length : ℤ) = g-r) := by
  by_cases h : a ≤ b
  · refine ⟨b-a,by omega,by simp,?_,?_⟩
    · have p := cycle_segment c adj a (b-a).toNat
      rw [show a + ((b-a).toNat : ℤ) = b by omega] at p
      obtain ⟨q,hq⟩ := p
      exact ⟨q,by omega⟩
    · have p := cycle_segment c adj b (g-(b-a)).toNat
      rw [show b + ((g-(b-a)).toNat : ℤ) = a+g by omega,period] at p
      obtain ⟨q,hq⟩ := p
      exact ⟨q.reverse,by rw [Walk.length_reverse]; omega⟩
  · refine ⟨b+g-a,by omega,⟨1,by ring⟩,?_,?_⟩
    · have p := cycle_segment c adj a (b+g-a).toNat
      rw [show a + ((b+g-a).toNat : ℤ) = b+g by omega,period] at p
      obtain ⟨q,hq⟩ := p
      exact ⟨q,by omega⟩
    · have p := cycle_segment c adj b (a-b).toNat
      rw [show b + ((a-b).toNat : ℤ) = a by omega] at p
      obtain ⟨q,hq⟩ := p
      exact ⟨q.reverse,by rw [Walk.length_reverse]; omega⟩

theorem boundary_map {A : Type} [Fintype A] [Nonempty A] [Fintype V]
    (g : ℤ) (hg : 23 ≤ g) (odd : g % 2 = 1)
    (size : (Fintype.card V : ℤ) + g ≤ 41)
    (girth : ∀ x : W, ∀ p : H.Walk x x, p.length % 2 = 1 → g ≤ p.length)
    (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1))) (period : ∀ i, c (i+g) = c i)
    (hc : G.Connected) (inc : G →g H)
    (atV : A → V) (label : A → ℤ) (rangeLab : ∀ a, 0 ≤ label a ∧ label a < g)
    (boundary : ∀ a, H.Adj (inc (atV a)) (c (label a))) :
    ∃ F : V → ℤ, (∀ x y, G.Adj x y → F y = F x + 1 ∨ F x = F y + 1) ∧
      ∀ a, g ∣ F (atV a) - label a - 1 ∨ g ∣ F (atV a) - label a + 1 := by
  have short (x : V) (p : G.Walk x x) (h : p.length % 2 = 1) : Fintype.card V < p.length := by
    have k := girth _ (p.map inc)
    rw [Walk.length_map] at k
    omega
  have step := dist_step hc short
  have color (a b x : V) : (G.dist a b + G.dist b x) % 2 = G.dist a x % 2 := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist b x
    rw [← hp]
    exact walk_parity step a p
  have arc (a b : A) := cycle_arcs c adj g period _ _ (rangeLab a) (rangeLab b)
  let r := fun a b => Classical.choose (arc a b)
  have bound (a b : A) (n : ℤ) (walk : ∃ p : H.Walk (c (label a)) (c (label b)), (p.length : ℤ) = n)
      (h : ((G.dist (atV a) (atV b) : ℤ) + 2 + n) % 2 = 1) :
      g ≤ (G.dist (atV a) (atV b) : ℤ) + 2 + n := by
    obtain ⟨q,hq⟩ := walk
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist (atV a) (atV b)
    have k := girth _ ((Walk.cons (boundary a).symm ((p.map inc).concat (boundary b))).append q.reverse)
    simp only [Walk.concat,Walk.length_append,Walk.length_cons,Walk.length_nil,
      Walk.length_map,Walk.length_reverse,hp] at k
    omega
  exact component_map (Classical.arbitrary A) g hg odd size G.Adj atV label G.dist r
    (fun _ => dist_self) (fun _ _ _ => hc.dist_triangle) (fun _ _ => dist_comm)
    (geodesic_vertices hc) step color
    (fun a b => (Classical.choose_spec (arc a b)).1)
    (fun a b => (Classical.choose_spec (arc a b)).2.1)
    (fun a b => bound a b _ (Classical.choose_spec (arc a b)).2.2.1)
    (fun a b => bound a b _ (Classical.choose_spec (arc a b)).2.2.2)

end KissingNumber.CycleFibers

-- CycleOutside

namespace KissingNumber.CycleFibers
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem outside_map [Fintype V]
    (g : ℤ) (hg : 23 ≤ g) (odd : g % 2 = 1)
    (size : (Fintype.card V : ℤ) + g ≤ 41)
    (girth : ∀ x : W, ∀ p : H.Walk x x, p.length % 2 = 1 → g ≤ p.length)
    (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1))) (period : ∀ i, c (i+g) = c i)
    (inc : G →g H) :
    ∃ F : V → ℤ, (∀ x y, G.Adj x y → F y = F x + 1 ∨ F x = F y + 1) ∧
      ∀ x i, 0 ≤ i → i < g → H.Adj (inc x) (c i) →
        g ∣ F x - i - 1 ∨ g ∣ F x - i + 1 := by
  classical
  have localMap (C : G.ConnectedComponent) :
      ∃ f : C → ℤ, (∀ x y, C.toSimpleGraph.Adj x y → f y = f x + 1 ∨ f x = f y + 1) ∧
        ∀ x : C, ∀ i, 0 ≤ i → i < g → H.Adj (inc x.val) (c i) →
          g ∣ f x - i - 1 ∨ g ∣ f x - i + 1 := by
    let _ : Fintype C := Fintype.ofFinite _
    have small : (Fintype.card C : ℤ) + g ≤ 41 := by
      have := Fintype.card_le_of_injective (fun x : C => x.val) Subtype.val_injective
      omega
    let h : C.toSimpleGraph →g H := inc.comp C.toSimpleGraph_hom
    let A := {z : C × Fin g.toNat // H.Adj (inc z.1.val) (c z.2.val)}
    have lift (x : C) (i : ℤ) (lo : 0 ≤ i) (hi : i < g) (e : H.Adj (inc x.val) (c i)) :
        ∃ a : A, a.val.1 = x ∧ (a.val.2.val : ℤ) = i := by
      refine ⟨⟨(x,⟨i.toNat,by omega⟩),?_⟩,rfl,by dsimp; omega⟩
      simpa only [Int.toNat_of_nonneg lo] using e
    by_cases ha : Nonempty A
    · let _ : Nonempty A := ha
      let _ : Fintype A := Fintype.ofFinite _
      obtain ⟨f,step,bound⟩ := boundary_map g hg odd small girth c adj period
        C.connected_toSimpleGraph h (fun a : A => a.val.1) (fun a => a.val.2.val)
        (fun a => by have := a.val.2.isLt; omega) (fun a => a.property)
      refine ⟨f,step,?_⟩
      intro x i lo hi e
      obtain ⟨a,rfl,rfl⟩ := lift x i lo hi e
      exact bound a
    · have short (x : C) (p : C.toSimpleGraph.Walk x x) (hp : p.length % 2 = 1) :
          Fintype.card C < p.length := by
        have k := girth _ (p.map h)
        rw [Walk.length_map] at k
        omega
      obtain ⟨o⟩ := C.connected_toSimpleGraph.nonempty
      refine ⟨fun x => C.toSimpleGraph.dist o x, ?_, ?_⟩
      · intro x y e
        have := dist_step C.connected_toSimpleGraph short o x y e
        dsimp
        omega
      intro x i lo hi e
      exact (ha ⟨(lift x i lo hi e).choose⟩).elim
  let f := fun C => Classical.choose (localMap C)
  let F := fun x => f (G.connectedComponentMk x) ⟨x,rfl⟩
  refine ⟨F,?_,fun x => (Classical.choose_spec (localMap (G.connectedComponentMk x))).2 ⟨x,rfl⟩⟩
  intro x y e
  let C := G.connectedComponentMk x
  have hy : y ∈ C := (C.mem_supp_congr_adj e).mp rfl
  have agree (D : G.ConnectedComponent) (hd : y ∈ D) : F y = f D ⟨y,hd⟩ := by
    have he : G.connectedComponentMk y = D := hd
    subst D
    rfl
  rw [agree C hy]
  exact (Classical.choose_spec (localMap C)).1 ⟨x,rfl⟩ ⟨y,hy⟩ e

end KissingNumber.CycleFibers

-- LongOddCycle

namespace KissingNumber.CycleFibers
open SimpleGraph

variable {W : Type} {H : SimpleGraph W}

def cycleStep (g a b : ℤ) := g ∣ a-b-1 ∨ g ∣ a-b+1

lemma cycleStep.symm {g a b : ℤ} (h : cycleStep g a b) : cycleStep g b a := by
  rcases h with h|h
  · right
    rw [show b-a+1 = -(a-b-1) by ring]
    exact (by obtain ⟨k,hk⟩ := h; exact ⟨-k, by rw [hk]; ring⟩)
  left
  rw [show b-a-1 = -(a-b+1) by ring]
  exact (by obtain ⟨k,hk⟩ := h; exact ⟨-k, by rw [hk]; ring⟩)

lemma cycle_shortcut (g : ℤ) (odd : g % 2 = 1)
    (girth : ∀ x : W, ∀ p : H.Walk x x, p.length % 2 = 1 → g ≤ p.length)
    (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1))) (period : ∀ i, c (i+g) = c i)
    (a b : ℤ) (ha : 0 ≤ a ∧ a < g) (hb : 0 ≤ b ∧ b < g)
    (p : H.Walk (c a) (c b)) :
    ∃ t : ℤ, g ∣ t-(b-a) ∧ |t| ≤ p.length ∧ t % 2 = (p.length : ℤ) % 2 := by
  obtain ⟨r,hr,hdiv,⟨q,hq⟩,⟨s,hs⟩⟩ := cycle_arcs c adj g period a b ha hb
  have u := girth _ (p.append q.reverse)
  have v := girth _ (p.append s.reverse)
  rw [Walk.length_append,Walk.length_reverse] at u v
  obtain ⟨t,ht,h1,h2⟩ := arc_bound (L:=(p.length : ℤ)) odd hr.1 hr.2 (by omega) (by omega)
  obtain ⟨j,hj⟩ := ht
  obtain ⟨k,hk⟩ := hdiv
  exact ⟨t,⟨j+k,by linarith⟩,h1,h2⟩

/-- Retraction to an odd closed walk of minimum odd length when at
most 41 vertices are available and that length is at least 23. -/
theorem long_odd_cycle [Fintype W] (card : Fintype.card W ≤ 41)
    (g : ℤ) (hg : 23 ≤ g) (odd : g % 2 = 1)
    (girth : ∀ x : W, ∀ p : H.Walk x x, p.length % 2 = 1 → g ≤ p.length)
    (c : ℤ → W) (adj : ∀ i, H.Adj (c i) (c (i+1))) (period : ∀ i, c (i+g) = c i) :
    ∃ F : W → ℤ, (∀ i, 0 ≤ i → i < g → F (c i) = i) ∧
      ∀ x y, H.Adj x y → cycleStep g (F x) (F y) := by
  classical
  let u := fun i : Fin g.toNat => c i.val
  have inj : Function.Injective u := by
    intro i j eq
    have hi := i.isLt
    have hj := j.isLt
    have zero : ∃ p : H.Walk (c i.val) (c j.val), p.length = 0 := by
      change ∃ p : H.Walk (u i) (u j), p.length = 0
      rw [eq]
      exact ⟨Walk.nil,rfl⟩
    obtain ⟨p,hp⟩ := zero
    obtain ⟨t,ht,le,_⟩ := cycle_shortcut g odd girth c adj period _ _ (by omega) (by omega) p
    rw [hp] at le
    rw [abs_le] at le
    have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega)
    apply Fin.ext
    omega
  let V := {x : W // x ∉ Set.range u}
  let embed : Fin g.toNat ⊕ V → W := Sum.elim u Subtype.val
  have he : Function.Injective embed := by
    rintro (i|x) (j|y) h
    · exact congrArg Sum.inl (inj h)
    · exact (y.property ⟨i,h⟩).elim
    · exact (x.property ⟨j,h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have size : (Fintype.card V : ℤ) + g ≤ 41 := by
    have h := Fintype.card_le_of_injective embed he
    rw [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let G : SimpleGraph V := H.induce (Set.range u)ᶜ
  let inc : G →g H := ⟨Subtype.val,fun h => h⟩
  obtain ⟨f,step,bd⟩ := outside_map g hg odd size girth c adj period inc
  let F := fun x : W => if h : x ∈ Set.range u then ((Classical.choose h).val : ℤ)
    else f ⟨x,h⟩
  have inside (i : Fin g.toNat) : F (u i) = i.val := by
    have hi : u i ∈ Set.range u := ⟨i,rfl⟩
    unfold F
    rw [dif_pos hi,inj (Classical.choose_spec hi)]
  have outside (x : V) : F x.val = f x := by
    unfold F
    rw [dif_neg x.property]
  have cross (x : V) (i : Fin g.toNat) (e : H.Adj x.val (u i)) : cycleStep g (F x.val) (F (u i)) := by
    rw [outside,inside]
    exact bd x i.val (by omega) (by have := i.isLt; omega) e
  refine ⟨F,?_,?_⟩
  · intro i lo hi
    have h := inside ⟨i.toNat,by omega⟩
    simpa only [u,Int.toNat_of_nonneg lo] using h
  intro x y e
  by_cases hx : x ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : y ∈ Set.range u
    · obtain ⟨j,rfl⟩ := hy
      rw [inside,inside]
      have hi := i.isLt
      have hj := j.isLt
      obtain ⟨t,ht,le,par⟩ := cycle_shortcut g odd girth c adj period i.val j.val
        (by omega) (by omega) (Walk.cons e Walk.nil)
      simp only [Walk.length_cons,Walk.length_nil] at le par
      rw [abs_le] at le
      rcases (show t = -1 ∨ t = 1 by omega) with h|h
      · left
        convert ht using 1
        omega
      · right
        convert ht using 1
        omega
    exact (cross ⟨y,hy⟩ i e.symm).symm
  by_cases hy : y ∈ Set.range u
  · obtain ⟨j,rfl⟩ := hy
    exact cross ⟨x,hx⟩ j e
  rw [show F x = _ from outside ⟨x,hx⟩,show F y = _ from outside ⟨y,hy⟩]
  rcases step ⟨x,hx⟩ ⟨y,hy⟩ e with h|h
  · right
    rw [show f ⟨x,hx⟩ - f ⟨y,hy⟩ + 1 = 0 by omega]; exact dvd_zero g
  · left
    rw [show f ⟨x,hx⟩ - f ⟨y,hy⟩ - 1 = 0 by omega]; exact dvd_zero g

end KissingNumber.CycleFibers

-- WalkRetraction

namespace KissingNumber.CycleFibers
open SimpleGraph

/-- In a graph of order at most 41, any shortest odd closed walk of
length at least 23 is a retract. The labels on all vertices lie in
the finite cyclic interval and every label is attained. -/
theorem walk_retraction {W : Type} [Fintype W] {H : SimpleGraph W}
    (card : Fintype.card W ≤ 41) {x : W} (p : H.Walk x x)
    (hg : 23 ≤ p.length) (odd : p.length % 2 = 1)
    (girth : ∀ y : W, ∀ q : H.Walk y y, q.length % 2 = 1 → p.length ≤ q.length) :
    ∃ F : W → Fin p.length,
      (∀ i : Fin p.length, F (p.getVert i.val) = i) ∧
      ∀ y z, H.Adj y z → cycleStep p.length (F y).val (F z).val := by
  let g : ℤ := p.length
  have pos : 0 < g := by unfold g; omega
  let c := fun i : ℤ => p.getVert (i % g).toNat
  have period (i : ℤ) : c (i+g) = c i := by simp [c]
  have adj (i : ℤ) : H.Adj (c i) (c (i+1)) := by
    have lo := Int.emod_nonneg i pos.ne'
    have hi := Int.emod_lt_of_pos i pos
    have h := p.adj_getVert_succ (i:=(i%g).toNat) (by change _ < g.toNat; omega)
    have next : (i+1) % g = (i%g+1)%g := by rw [Int.emod_add_emod]
    unfold c
    rw [next]
    by_cases endpt : i % g + 1 = g
    · rw [endpt,Int.emod_self]
      rw [show (i%g).toNat + 1 = p.length by unfold g at *; omega] at h
      simpa using h
    · rw [Int.emod_eq_of_lt (show 0 ≤ i%g+1 by omega) (show i%g+1 < g by omega),
          show (i%g+1).toNat = (i%g).toNat+1 by omega]
      exact h
  obtain ⟨f,hf,he⟩ := long_odd_cycle card g (by unfold g; omega) (by unfold g; omega)
    (fun y q h => by unfold g; exact_mod_cast girth y q h) c adj period
  let F := fun y => (⟨(f y % g).toNat,by
    have := Int.emod_lt_of_pos (f y) pos
    unfold g at *
    omega⟩ : Fin p.length)
  refine ⟨F,?_,?_⟩
  · intro i
    have lo : 0 ≤ (i.val : ℤ) := by omega
    have hi : (i.val : ℤ) < g := by unfold g; omega
    have h := hf _ lo hi
    simp only [c,Int.emod_eq_of_lt lo hi,Int.toNat_natCast] at h
    apply Fin.ext
    simp only [F,h,Int.emod_eq_of_lt lo hi,Int.toNat_natCast]
  intro y z e
  have eq (a : W) : ((F a).val : ℤ) = f a - g * (f a / g) := by
    dsimp only [F]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.emod_def]
  change cycleStep g _ _
  rw [eq y,eq z]
  rcases he y z e with ⟨k,hk⟩|⟨k,hk⟩
  · left
    exact ⟨k - f y / g + f z / g,by linarith⟩
  · right
    exact ⟨k - f y / g + f z / g,by linarith⟩
end KissingNumber.CycleFibers

-- CycleFibers

namespace KissingNumber.CycleFibers

/-- Total number of vertices on the alternating independent side. -/
def side (n : ℕ → ℤ) (r i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, n (i + 1 + 2*j)

theorem partition (n : ℕ → ℤ) (r i : ℕ) :
    n i + side n r i + side n r (i+1) =
      ∑ j ∈ Finset.range (2*r+1), n (i+j) := by
  unfold side
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*r.succ+1 = 2*r+1+1+1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ r, Finset.sum_range_succ _ (2*r+1+1), Finset.sum_range_succ _ (2*r+1)]
    rw [show i+1+2*r = i+(2*r+1) by omega,
        show i+1+1+2*r = i+(2*r+1+1) by omega]
    omega

/-- Each excess vertex belongs to one endpoint of a doubled edge,
counted with multiplicity. -/
theorem decomposition (n : ℕ → ℤ) (r : ℕ)
    (total : ∀ i, (∑ j ∈ Finset.range (2*r+1), n (i+j)) = 41)
    (independent : ∀ i, side n r i ≤ 20) :
    ∃ d : ℕ → ℕ, (∀ i, n i = 1 + (d i : ℤ) + d (i+1)) ∧
      (∀ i, 41 - side n r i = 21 + (d i : ℤ)) := by
  refine ⟨fun i => (20 - side n r i).toNat, ?_, ?_⟩
  · intro i
    dsimp only
    have h := partition n r i
    rw [total] at h
    have := independent i
    have := independent (i+1)
    omega
  · intro i
    dsimp only
    have := independent i
    omega

end KissingNumber.CycleFibers

-- FiberCounts

namespace KissingNumber.CycleFibers
open SimpleGraph Finset

lemma small_dvd {a g : ℤ} (h : g ∣ a) (l : -g < a) (u : a < g) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)

lemma mod_difference {a b g : ℕ} {k : ℤ}
    (h : (g : ℤ) ∣ ((a % g : ℕ) : ℤ) - ((b % g : ℕ) : ℤ) + k) :
    (g : ℤ) ∣ (a : ℤ) - b + k := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j + (a/g : ℕ) - (b/g : ℕ),?_⟩
  have ha := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div a g)
  have hb := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div b g)
  simp only [Nat.cast_add,Nat.cast_mul] at ha hb
  linarith

lemma cyclic_inj (g i a b : ℕ) (ha : a < g) (hb : b < g)
    (e : (i+a)%g = (i+b)%g) : a = b := by
  have h := mod_difference (g:=g) (a:=i+a) (b:=i+b) (k:=0) (by rw [e]; simp)
  have := small_dvd h (by omega) (by omega)
  omega

lemma alternate_nonedge (i r a b : ℕ) (ha : a < r) (hb : b < r) :
    ¬ cycleStep (2*r+1 : ℕ) ((i+1+2*a)%(2*r+1) : ℕ) ((i+1+2*b)%(2*r+1) : ℕ) := by
  intro e
  rcases e with h|h
  · rw [sub_eq_add_neg _ (1:ℤ)] at h
    have := small_dvd (mod_difference h) (by omega) (by omega)
    omega
  have := small_dvd (mod_difference h) (by omega) (by omega)
  omega

variable {W : Type} [Fintype W] {H : SimpleGraph W}
def counts {g : ℕ} (F : W → Fin g) (i : ℕ) : ℤ :=
  (Finset.univ.filter fun x => (F x).val = i % g).card

lemma sum_counts {g : ℕ} (F : W → Fin g) (s : Finset ℕ) (h : ℕ → ℕ)
    (inj : Set.InjOn (fun i => h i % g) s) :
    (∑ i ∈ s, counts F (h i)) =
      ((Finset.univ.filter fun x => (F x).val ∈ s.image (fun j => h j % g)).card : ℤ) := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter _ _ (fun x => (F x).val),Finset.sum_image inj,
    Nat.cast_sum]
  rfl

lemma all_counts {g : ℕ} (F : W → Fin g) (i : ℕ) :
    (∑ j ∈ Finset.range g, counts F (i+j)) = Fintype.card W := by
  have inj : Set.InjOn (fun j => (i+j)%g) (Finset.range g) := by
    intro a ha b hb e
    exact cyclic_inj _ i a b (mem_range.mp ha) (mem_range.mp hb) e
  have cover : (Finset.range g).image (fun j => (i+j)%g) = Finset.range g := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ (by have := mem_range.mp hj; omega))
    · rw [Finset.card_image_of_injOn inj]
  rw [sum_counts F _ (fun j => i+j) inj,cover]
  simp

lemma side_counts {r : ℕ} (F : W → Fin (2*r+1))
    (step : ∀ x y, H.Adj x y → cycleStep (2*r+1 : ℕ) (F x).val (F y).val)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20)
    (i : ℕ) : side (counts F) r i ≤ 20 := by
  let h := fun j => i+1+2*j
  have inj : Set.InjOn (fun j => h j % (2*r+1)) (Finset.range r) := by
    intro a ha b hb e
    have := mem_range.mp ha
    have := mem_range.mp hb
    have := cyclic_inj (2*r+1) (i+1) (2*a) (2*b) (by omega) (by omega) e
    omega
  unfold side
  rw [sum_counts F _ h inj]
  apply Int.ofNat_le.mpr
  apply alpha
  intro x hx y hy e
  obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_filter.mp hx).2
  obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_filter.mp hy).2
  have adj := step x y e
  rw [← ea,← eb] at adj
  exact alternate_nonedge i r a b (mem_range.mp ha) (mem_range.mp hb) adj


theorem mark_counts {r : ℕ} (F : W → Fin (2*r+1))
    (card : Fintype.card W = 41)
    (step : ∀ x y, H.Adj x y → cycleStep (2*r+1 : ℕ) (F x).val (F y).val)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20) :
    ∃ d : ℕ → ℕ, (∀ i, counts F i = 1 + (d i : ℤ) + d (i+1)) ∧
      (∀ i, 41 - side (counts F) r i = 21 + (d i : ℤ)) ∧
      (∀ i, d (i+(2*r+1)) = d i) ∧
      (∑ i ∈ Finset.range (2*r+1), d i) + r = 20 := by
  have tot (i : ℕ) : (∑ j ∈ Finset.range (2*r+1), counts F (i+j)) = 41 := by
    rw [all_counts,card]; norm_num
  obtain ⟨d,hd,hw⟩ := decomposition (counts F) r tot (side_counts F step alpha)
  have period (i : ℕ) : d (i+(2*r+1)) = d i := by
    have h : side (counts F) r (i+(2*r+1)) = side (counts F) r i := by
      unfold side
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold counts
      rw [show i+(2*r+1)+1+2*j = i+1+2*j+(2*r+1) by omega,Nat.add_mod_right]
    have := hw (i+(2*r+1))
    have := hw i
    omega
  refine ⟨d,hd,hw,period,?_⟩
  have shift : (∑ i ∈ Finset.range (2*r+1), d (i+1)) =
      ∑ i ∈ Finset.range (2*r+1), d i := by
    have s := Finset.sum_range_succ' d (2*r+1)
    rw [Finset.sum_range_succ] at s
    have h := period 0
    rw [zero_add] at h
    omega
  have h := tot 0
  simp only [zero_add,hd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,← Nat.cast_sum,shift] at h
  omega

end KissingNumber.CycleFibers

-- FiberCut
namespace KissingNumber.CycleFibers
open SimpleGraph Finset

lemma even_step (i r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r)
    (h : cycleStep (2*r+1 : ℕ) ((i+2*a)%(2*r+1) : ℕ) ((i+2*b)%(2*r+1) : ℕ)) :
    (a = 0 ∧ b = r) ∨ (b = 0 ∧ a = r) := by
  by_contra hn
  rcases h with h|h
  · rw [sub_eq_add_neg _ (1:ℤ)] at h
    have := small_dvd (mod_difference h) (by omega) (by omega)
    omega
  have := small_dvd (mod_difference h) (by omega) (by omega)
  omega

variable {W : Type} [Fintype W] {H : SimpleGraph W} {r : ℕ}

def cut (F : W → Fin (2*r+1)) (i : ℕ) : Finset W :=
  Finset.univ.filter fun x =>
    (F x).val ∈ (Finset.range (r+1)).image (fun j => (i+2*j)%(2*r+1))

lemma cut_card (F : W → Fin (2*r+1)) (i : ℕ) :
    ((cut F i).card : ℤ) + side (counts F) r i = Fintype.card W := by
  have inj : Set.InjOn (fun j => (i+2*j)%(2*r+1)) (Finset.range (r+1)) := by
    intro a ha b hb e
    have := mem_range.mp ha
    have := mem_range.mp hb
    have := cyclic_inj (2*r+1) i (2*a) (2*b) (by omega) (by omega) e
    omega
  unfold cut
  rw [← sum_counts F _ (fun j => i+2*j) inj,Finset.sum_range_succ']
  have h : (∑ j ∈ Finset.range r,counts F (i+2*(j+1))) = side (counts F) r (i+1) := by
    unfold side
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show i+2*(j+1) = i+1+1+2*j by omega]
  rw [h,mul_zero,add_zero]
  have tot := partition (counts F) r i
  rw [all_counts] at tot
  omega

lemma cut_edge (F : W → Fin (2*r+1))
    (step : ∀ x y, H.Adj x y → cycleStep (2*r+1 : ℕ) (F x).val (F y).val)
    (i : ℕ) {x y : W} (hx : x ∈ cut F i) (hy : y ∈ cut F i) (e : H.Adj x y) :
    ((F x).val = i%(2*r+1) ∧ (F y).val = (i+2*r)%(2*r+1)) ∨
    ((F y).val = i%(2*r+1) ∧ (F x).val = (i+2*r)%(2*r+1)) := by
  obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_filter.mp hx).2
  obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_filter.mp hy).2
  have adj := step x y e
  rw [← ea,← eb] at adj ⊢
  rcases even_step i r a b (Nat.le_of_lt_succ (mem_range.mp ha))
      (Nat.le_of_lt_succ (mem_range.mp hb)) adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

/-- After deleting at most d marked vertices, every such cut still
contains an edge. The previous lemma confines it to two fibers. -/
lemma cut_survives [DecidableEq W] (F : W → Fin (2*r+1))
    (card : Fintype.card W = 41)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20)
    (i d : ℕ) (hd : 41 - side (counts F) r i = 21 + (d : ℤ))
    (remove : Finset W) (small : remove.card ≤ d) :
    ∃ x ∈ cut F i \ remove, ∃ y ∈ cut F i \ remove, H.Adj x y := by
  by_contra! h
  have := alpha _ h
  have hc := cut_card F i
  have := Finset.le_card_sdiff (t := cut F i) (s := remove)
  omega

end KissingNumber.CycleFibers

-- MarkedWalk

namespace KissingNumber.CycleFibers
open SimpleGraph

/-- The cyclic fiber decomposition for the long odd girth branch.
The offset i ranges over all natural numbers and counts wraps modulo
the length of the walk. -/
theorem marked_walk {W : Type} [Fintype W] {H : SimpleGraph W}
    (card : Fintype.card W = 41)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20)
    {x : W} (p : H.Walk x x) (r : ℕ) (hr : 11 ≤ r) (len : p.length = 2*r+1)
    (girth : ∀ y : W, ∀ q : H.Walk y y, q.length % 2 = 1 → p.length ≤ q.length) :
    ∃ (F : W → Fin (2*r+1)) (d : ℕ → ℕ),
      (∀ i : Fin (2*r+1), F (p.getVert i.val) = i) ∧
      (∀ y z, H.Adj y z → cycleStep (2*r+1 : ℕ) (F y).val (F z).val) ∧
      (∀ i, counts F i = 1 + (d i : ℤ) + d (i+1)) ∧
      (∀ i, 41 - side (counts F) r i = 21 + (d i : ℤ)) ∧
      (∀ i, d (i+(2*r+1)) = d i) ∧
      (∑ i ∈ Finset.range (2*r+1), d i) + r = 20 := by
  have ret := walk_retraction card.le p (by omega) (by omega) girth
  rw [len] at ret
  obtain ⟨F,fixed,step⟩ := ret
  obtain ⟨d,h⟩ := mark_counts F card step alpha
  exact ⟨F,d,fixed,step,h⟩

end KissingNumber.CycleFibers

theorem solution {W : Type} [Fintype W] {H : SimpleGraph W}
    (card : Fintype.card W = 41)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20)
    {x : W} (p : H.Walk x x) (r : ℕ) (hr : 11 ≤ r) (len : p.length = 2*r+1)
    (girth : ∀ y : W, ∀ q : H.Walk y y, q.length % 2 = 1 → p.length ≤ q.length) :
    ∃ (F : W → Fin (2*r+1)) (d : ℕ → ℕ),
      (∀ i : Fin (2*r+1), F (p.getVert i.val) = i) ∧
      (∀ y z, H.Adj y z → 
        ((↑(2*r+1 : ℕ) : ℤ) ∣ ((F y).val : ℤ) - (F z).val - (1 : ℤ) ∨
         (↑(2*r+1 : ℕ) : ℤ) ∣ ((F y).val : ℤ) - (F z).val + (1 : ℤ))) ∧
      (∀ i : ℕ, ((Finset.univ.filter fun v => (F v).val = i % (2*r+1)).card : ℤ) = 1 + (d i : ℤ) + d (i+1)) ∧
      (∀ i : ℕ, 41 - (∑ j ∈ Finset.range r, ((Finset.univ.filter fun v => (F v).val = (i+1+2*j) % (2*r+1)).card : ℤ)) = 21 + (d i : ℤ)) ∧
      (∀ i : ℕ, d (i+(2*r+1)) = d i) ∧
      (∑ i ∈ Finset.range (2*r+1), d i) + r = 20 := by
  exact KissingNumber.CycleFibers.marked_walk card alpha p r hr len girth
