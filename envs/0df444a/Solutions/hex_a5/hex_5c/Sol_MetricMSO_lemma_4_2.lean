-- Prove2me | solution 1 for MetricMSO.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T10:26:30.321099+00:00
-- url     : https://prove2.me/submissions/81b6af23-8b00-4323-bd50-81c128d653d7

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring.RingNF
import Definitions.hex_a6.hex_9b.Def_MetricMSO_EqGC
import Definitions.hex_15.hex_50.Def_MetricMSO_cbl
import Definitions.hex_3c.hex_99.Def_MetricMSO_arcBeta
import Theorems.hex_60.hex_b6.Thm_MetricMSO_lemma_4_1

set_option autoImplicit false

namespace FPTFoundation.Metric42

/-- A multiple of the modulus with absolute value smaller than it is zero. -/
theorem eq_zero_of_intCast_eq_zero_of_abs_lt
    {N : ℕ} {x : ℤ} (h : (x : ZMod N) = 0) (hx : |x| < (N : ℤ)) : x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x N).mp h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.abs_eq_natAbs] at hx
  rw [Int.natAbs_natCast]
  exact Int.ofNat_lt.mp hx

/-- Two representatives in [-K,K] coincide if the modulus exceeds 2K. -/
theorem small_representative_unique {N : ℕ} {K x y : ℤ}
    (hN : 2 * K < (N : ℤ)) (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hcast : (x : ZMod N) = (y : ZMod N)) : x = y := by
  have hc : ((x - y : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, hcast, sub_self]
  have hsmall : |x - y| < (N : ℤ) := (abs_sub x y).trans_lt (by omega)
  have hz := eq_zero_of_intCast_eq_zero_of_abs_lt hc hsmall
  omega

/-- Signed sum of an arbitrary oriented edge weight along a walk. -/
def walkWeight {V : Type} {G : SimpleGraph V} (d : V → V → ℤ) :
    {a b : V} → G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => d a b + walkWeight d p

/-- Modular edge differences telescope on a walk. -/
theorem walkWeight_cast {V : Type} {G : SimpleGraph V} {N : ℕ}
    (d : V → V → ℤ) (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a)
    {a b : V} (p : G.Walk a b) :
    (walkWeight d p : ZMod N) = c b - c a := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [walkWeight, Int.cast_add, hc _ _ h, ih]
    rw [add_comm, sub_add_sub_cancel]

theorem abs_walkWeight_le {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {K : ℤ} (_hK : 0 ≤ K)
    (hd : ∀ a b, G.Adj a b → |d a b| ≤ K)
    {a b : V} (p : G.Walk a b) :
    |walkWeight d p| ≤ K * (p.length : ℤ) := by
  induction p with
  | nil => simp [walkWeight]
  | cons h p ih =>
    simp only [walkWeight, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one]
    simpa only [add_comm] using (abs_add_le _ _).trans (add_le_add (hd _ _ h) ih)

/-- A short closed walk has zero integral period for bounded modular increments. -/
theorem short_closed_walk_zero {V : Type} {G : SimpleGraph V} {N : ℕ}
    (d : V → V → ℤ) (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a)
    {K : ℤ} (hK : 0 ≤ K) (hd : ∀ a b, G.Adj a b → |d a b| ≤ K)
    {a : V} (p : G.Walk a a) (hlen : K * (p.length : ℤ) < (N : ℤ)) :
    walkWeight d p = 0 := by
  apply eq_zero_of_intCast_eq_zero_of_abs_lt
  · rw [walkWeight_cast d c hc p, sub_self]
  · exact (abs_walkWeight_le d hK hd p).trans_lt hlen


@[simp] theorem walkWeight_append {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkWeight d (p.append q) = walkWeight d p + walkWeight d q := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ _ ih => simp [walkWeight, ih, add_assoc]

theorem walkWeight_reverse {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) :
    walkWeight d p.reverse = -walkWeight d p := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight, ih, add_zero,
      hs _ _ h]
    omega

/-- Zero periods give path independence, without any connectivity hypothesis. -/
theorem walkWeight_path_independent {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hzero : ∀ (a : V) (p : G.Walk a a), walkWeight d p = 0)
    {a b : V} (p q : G.Walk a b) :
    walkWeight d p = walkWeight d q := by
  have h := hzero a (p.append q.reverse)
  rw [walkWeight_append, walkWeight_reverse d hs] at h
  omega

/-- McShane's finite minimum formula in the integer-valued setting.
The integer score d can be supplied by graph distances on one component. -/
theorem finite_lipschitz_extension {V : Type} (s : Finset V) (hne : s.Nonempty)
    (q : V → ℤ) (d : V → V → ℤ) (R : V → V → Prop)
    (hzero : ∀ a ∈ s, d a a = 0)
    (hq : ∀ a ∈ s, ∀ b ∈ s, q b ≤ q a + d a b)
    (hedge : ∀ a ∈ s, ∀ x y, R x y → |d a y - d a x| ≤ 1) :
    ∃ q' : V → ℤ, (∀ a ∈ s, q' a = q a) ∧ ∀ x y, R x y → |q' y - q' x| ≤ 1 := by
  let scores (x : V) : Finset ℤ := s.image (fun a => q a + d a x)
  have hne' (x : V) : (scores x).Nonempty := hne.image _
  let q' (x : V) : ℤ := (scores x).min' (hne' x)
  have below (a : V) (ha : a ∈ s) (x : V) : q' x ≤ q a + d a x :=
    (scores x).min'_le _ (Finset.mem_image_of_mem _ ha)
  have attained (x : V) : ∃ a ∈ s, q a + d a x = q' x :=
    Finset.mem_image.mp ((scores x).min'_mem (hne' x))
  refine ⟨q', ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, herm⟩ := attained x
    have h := below x hx x
    have he := hq a ha x hx
    rw [hzero x hx, add_zero] at h
    omega
  · intro x y hxy
    obtain ⟨a, ha, has⟩ := attained x
    obtain ⟨b, hb, hbs⟩ := attained y
    have ha' := below a ha y
    have hb' := below b hb x
    have hda := abs_le.mp (hedge a ha x y hxy)
    have hdb := abs_le.mp (hedge b hb x y hxy)
    exact abs_le.mpr (by omega)


/-- Parity descent for integral periods. If every period can be halved while
staying in the same class, then every period is zero. In the intended use,
the class is the image of the integral circulation lattice. Subtracting a
parity-matching sum of short cycles changes no period; the even residual is
then divided by two. -/
theorem integer_periods_zero_of_halving (S : Set ℤ)
    (halve : ∀ x ∈ S, ∃ y ∈ S, x = 2 * y) :
    ∀ x ∈ S, x = 0 := by
  have h (n : ℕ) : ∀ x ∈ S, x.natAbs = n → x = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hzero : x = 0
      · exact hzero
      · obtain ⟨y, hy, hxy⟩ := halve x hx
        have hy0 : y ≠ 0 := by
          intro he
          rw [he, mul_zero] at hxy
          exact hzero hxy
        have ht : x.natAbs = 2 * y.natAbs := by
          rw [hxy, Int.natAbs_mul]; rfl
        have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
        have hlt : y.natAbs < n := by omega
        have yz := ih y.natAbs hlt y hy rfl
        exact (hy0 yz).elim
  intro x hx
  exact h x.natAbs x hx rfl


/-- Integer one-Lipschitz potentials extend from an isometric connected induced
subgraph, without assuming that the ambient graph is connected. -/
theorem extend_from_isometric_induced {V : Type} {G : SimpleGraph V} (C : Finset V)
    (hne : C.Nonempty) (q : V → ℤ)
    (hConn : (G.induce (C : Set V)).Preconnected)
    (hIso : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).dist a b = G.dist a b)
    (hLip : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |q b - q a| ≤ 1) :
    ∃ q' : V → ℤ,
      (∀ a ∈ C, q' a = q a) ∧ ∀ a b, G.Adj a b → |q' b - q' a| ≤ 1 := by
  let H := G.induce (C : Set V)
  let δ (a b : (C : Set V)) : ℤ := q b - q a
  have lip (a b : (C : Set V)) (hab : H.Adj a b) : |δ a b| ≤ 1 :=
    hLip _ a.property _ b.property hab
  have telescope {a b : (C : Set V)} (p : H.Walk a b) : walkWeight δ p = δ a b := by
    induction p with
    | nil => simp [walkWeight, δ]
    | cons _ _ ih => simp only [walkWeight, ih, δ]; omega
  refine finite_lipschitz_extension C hne q (fun a b => G.dist a b) G.Adj
    (fun a _ => by simp) ?_ ?_
  · intro a ha b hb
    let av : (C : Set V) := ⟨a, ha⟩
    let bv : (C : Set V) := ⟨b, hb⟩
    obtain ⟨p, hp⟩ := (hConn av bv).exists_walk_length_eq_dist
    have h := abs_walkWeight_le δ (K := 1) (by decide) lip p
    rw [telescope p, one_mul, hp, hIso av bv] at h
    have hh := (abs_le.mp h).2
    change q b - q a ≤ (G.dist a b : ℤ) at hh
    omega
  · intro a _ x y hxy
    apply abs_le.mpr
    rcases hxy.diff_dist_adj (u := a) with h | h | h <;> omega


/-- From a one-Lipschitz potential on an isometric cycle, obtain the modular
certificate in the exact shape of the right side of Lemma 4.2 (for an
already chosen signed edge datum β). -/
theorem modular_certificate_of_cycle_potential {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (C : Finset V) {v : V} (p : G.Walk v v)
    (hC : p.support.toFinset = C)
    (hIso : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).dist a b = G.dist a b)
    (N : ℕ) (β : V → V → ℤ) (q : V → ℤ)
    (hβ : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → q b - q a = β a b)
    (hLip : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |q b - q a| ≤ 1) :
    ∃ c : V → ZMod N,
      (∀ a b, G.Adj a b →
        ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N)) ∧
      (∀ a ∈ C, ∀ b ∈ C, G.Adj a b → c b - c a = (β a b : ZMod N)) := by
  have hv : v ∈ C := by rw [← hC]; simp
  have hcon : (G.induce (C : Set V)).Preconnected := by
    have hset : (C : Set V) = {x | x ∈ p.support} := by rw [← hC]; ext x; simp
    rw [hset]
    exact p.connected_induce_support.preconnected
  obtain ⟨q', hq, hqLip⟩ := extend_from_isometric_induced C ⟨v, hv⟩ q hcon hIso hLip
  refine ⟨fun a => (q' a : ZMod N), ?_, ?_⟩
  · intro a b h
    refine ⟨q' b - q' a, ?_, by rw [Int.cast_sub]⟩
    have hsmall := abs_le.mp (hqLip a b h)
    have hv3 : q' b - q' a = -1 ∨ q' b - q' a = 0 ∨ q' b - q' a = 1 := by omega
    rcases hv3 with h1 | h1 | h1 <;> rw [h1] <;> simp
  · intro a ha b hb h
    rw [← Int.cast_sub, hq a ha, hq b hb, hβ a ha b hb h]


@[simp] theorem walkWeight_copy {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {a b a' b' : V} (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight d (p.copy ha hb) = walkWeight d p := by
  subst a'; subst b'; simp

/-- A skew edge weighting with zero closed-walk periods is an exact gradient.
Choice of a root per connected component also covers disconnected graphs. -/
theorem exists_integer_potential {V : Type} {G : SimpleGraph V} (d : V → V → ℤ)
    (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hzero : ∀ (a : V) (p : G.Walk a a), walkWeight d p = 0) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  classical
  let root (a : V) : V := (G.connectedComponentMk a).out
  have hr (a : V) : G.Reachable (root a) a := by
    apply SimpleGraph.ConnectedComponent.exact
    exact Quot.out_eq _
  let p (a : V) : G.Walk (root a) a := Classical.choice (hr a)
  refine ⟨fun a => walkWeight d (p a), ?_⟩
  intro a b hab
  have hroot : root a = root b :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hab.reachable)
  have hq : walkWeight d (p b) = walkWeight d ((p a).append hab.toWalk) := by
    have h := walkWeight_path_independent d hs hzero (p b)
      (((p a).append hab.toWalk).copy hroot rfl)
    simpa using h
  change walkWeight d (p b) - walkWeight d (p a) = d a b
  rw [hq, walkWeight_append]
  change walkWeight d (p a) + (d a b + 0) - walkWeight d (p a) = d a b
  omega


/-- Convert a finite cyclic labeling into a skew integer edge weighting, with
zero periods on every closed walk short enough for the modulus. -/
theorem lift_modular_weight {V : Type} {G : SimpleGraph V} {N : ℕ} (hN : 4 < N)
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N)) :
    ∃ d : V → V → ℤ,
      (∀ a b, G.Adj a b → |d a b| ≤ 2) ∧
      (∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a) ∧
      (∀ a b, G.Adj a b → d b a = -d a b) ∧
      (∀ (a : V) (p : G.Walk a a), 2 * p.length < N → walkWeight d p = 0) := by
  classical
  let d (a b : V) : ℤ := if h : G.Adj a b then Classical.choose (hc a b h) else 0
  have hd (a b : V) (h : G.Adj a b) :
      d a b ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ (d a b : ZMod N) = c b - c a := by
    rw [show d a b = Classical.choose (hc a b h) from dif_pos h]
    exact ⟨(Classical.choose_spec (hc a b h)).1, (Classical.choose_spec (hc a b h)).2.symm⟩
  have habs (a b : V) (h : G.Adj a b) : |d a b| ≤ 2 := by
    have hm := (hd a b h).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact abs_le.mpr (by omega)
  have hcast (a b : V) (h : G.Adj a b) : (d a b : ZMod N) = c b - c a := (hd a b h).2
  refine ⟨d, habs, hcast, ?_, ?_⟩
  · intro a b h
    apply small_representative_unique (K := 2) (N := N) (by omega)
      (habs b a h.symm) (by simpa only [abs_neg] using habs a b h)
    rw [Int.cast_neg, hcast b a h.symm, hcast a b h, neg_sub]
  · intro a p hlen
    exact short_closed_walk_zero d c hcast (K := 2) (by decide) habs p (by omega)


/-- A skew weighting of a forest is an exact integral gradient. -/
theorem exists_integer_potential_of_acyclic {V : Type} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (d : V → V → ℤ)
    (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  classical
  let root (a : V) : V := (G.connectedComponentMk a).out
  have hr (a : V) : G.Reachable (root a) a :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  let p (a : V) : G.Path (root a) a := (Classical.choice (hr a)).toPath
  refine ⟨fun a => walkWeight d (p a).val, ?_⟩
  intro a b hab
  have hroot : root a = root b :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hab.reachable)
  let pa := (p a).val
  let pb := (p b).val.copy hroot.symm rfl
  have ha : pa.IsPath := (p a).property
  have hb : pb.IsPath := ((p b).val.isPath_copy _ _).mpr (p b).property
  have hwb : walkWeight d pb = walkWeight d (p b).val := walkWeight_copy d _ _ _
  change walkWeight d (p b).val - walkWeight d pa = d a b
  rw [← hwb]
  by_cases h : a ∈ pb.support
  · have heq := hG.path_concat ha hb hab h
    rw [heq, SimpleGraph.Walk.concat_eq_append, walkWeight_append]
    change walkWeight d pa + (d a b + 0) - walkWeight d pa = d a b
    omega
  · have hm := hG.mem_support_of_ne_mem_support_of_adj_of_isPath ha hb hab h
    have heq := hG.path_concat hb ha hab.symm hm
    rw [heq, SimpleGraph.Walk.concat_eq_append, walkWeight_append]
    change walkWeight d pb - (walkWeight d pb + (d b a + 0)) = d a b
    rw [hs a b hab]
    omega


open scoped BigOperators

/-- Darts' signed weights reduced modulo two descend to unoriented pairs. -/
noncomputable def modTwoEdgeWeight {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    Sym2 V → ZMod 2 := by
  classical
  refine Sym2.lift ⟨fun a b => if G.Adj a b then (d a b : ZMod 2) else 0, ?_⟩
  intro a b
  dsimp only
  by_cases h : G.Adj a b
  · rw [if_pos h, if_pos h.symm, hs a b h, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  · rw [if_neg h, if_neg (fun hn => h hn.symm)]

theorem modTwoEdgeWeight_mk {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (h : G.Adj a b) :
    modTwoEdgeWeight d hs s(a,b) = (d a b : ZMod 2) := by
  classical
  simp [modTwoEdgeWeight, Sym2.lift_mk, h]

/-- Dot product with the unoriented mod-two edge weights. -/
noncomputable def parityEval {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    (Sym2 V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ e, x e * modTwoEdgeWeight d hs e
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' z x := by simp [mul_assoc, ← Finset.mul_sum]

/-- The characteristic vector of the edge support, exactly as in the card. -/
noncomputable def edgeIndicator {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (e : Sym2 V) : ZMod 2 := by
  classical
  exact if e ∈ p.edges then 1 else 0

theorem walkWeight_modTwo {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) :
    (walkWeight d p : ZMod 2) = (p.edges.map (modTwoEdgeWeight d hs)).sum := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [walkWeight, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      Int.cast_add, ih, modTwoEdgeWeight_mk d hs h]

/-- For a trail each unsigned edge occurs once, so mod-two summation is
evaluation against the characteristic vector used in the binary cycle span. -/
theorem parityEval_edgeIndicator {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) (ht : p.IsTrail) :
    parityEval d hs (edgeIndicator p) = (walkWeight d p : ZMod 2) := by
  classical
  change (∑ e : Sym2 V, edgeIndicator p e * modTwoEdgeWeight d hs e) = _
  rw [walkWeight_modTwo d hs, ← List.sum_toFinset (modTwoEdgeWeight d hs) ht.edges_nodup]
  simp only [edgeIndicator, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp


/-- The vectors of short simple cycles. The span of this set is the one
appearing in the Prove2Me cycle-basis-length definition. -/
def shortVectors {V : Type} (G : SimpleGraph V) (L : ℕ) : Set (Sym2 V → ZMod 2) :=
  {x | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ L ∧ x = edgeIndicator p}

/-- Vanishing of integral periods on short generators implies modular
vanishing on any simple cycle in their binary span. -/
theorem cycle_period_modTwo_eq_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : ℕ)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hz : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight d p = 0)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    (walkWeight d p : ZMod 2) = 0 := by
  have hle : Submodule.span (ZMod 2) (shortVectors G L) ≤ (parityEval d hs).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, c, hc, hlen, rfl⟩
    change edgeIndicator c ∈ (parityEval d hs).ker
    rw [LinearMap.mem_ker, parityEval_edgeIndicator d hs c hc.isTrail, hz v c hc hlen]
    simp
  simpa only [LinearMap.mem_ker, parityEval_edgeIndicator d hs p hp.isTrail] using hle (hspan v p hp)

/-- Signed weight of a walk in a subgraph is unchanged when mapped into the
ambient graph. -/
@[simp] theorem walkWeight_mapLe {V : Type} {F G : SimpleGraph V} (hle : F ≤ G) (d : V → V → ℤ)
    {a b : V} (p : F.Walk a b) : walkWeight d (p.mapLe hle) = walkWeight d p := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa [walkWeight, SimpleGraph.Walk.mapLe] using ih

theorem walkWeight_eq_zero_on_subgraph {V : Type} {F : SimpleGraph V}
    (d : V → V → ℤ) (h : ∀ a b, F.Adj a b → d a b = 0)
    {a b : V} (p : F.Walk a b) : walkWeight d p = 0 := by
  induction p with
  | nil => rfl
  | cons ha _ ih => simp [walkWeight, h _ _ ha, ih]

/-- For a weighting zero on a spanning forest, the fundamental cycle of a
nonforest edge isolates exactly that edge's weight. -/
theorem off_forest_edge_period {V : Type} {F G : SimpleGraph V}
    (hle : F ≤ G) (hr : F.Reachable = G.Reachable)
    (d : V → V → ℤ) (hzero : ∀ a b, F.Adj a b → d a b = 0)
    {a b : V} (hab : G.Adj a b) (hnot : ¬ F.Adj a b) :
    ∃ p : G.Walk a a, p.IsCycle ∧ walkWeight d p = d a b := by
  classical
  have hb : F.Reachable b a := hr ▸ hab.symm.reachable
  let p : F.Path b a := hb.some.toPath
  let p' : G.Walk b a := p.val.mapLe hle
  refine ⟨.cons hab p', ?_, ?_⟩
  · apply (SimpleGraph.Walk.cons_isCycle_iff p' hab).mpr
    refine ⟨(SimpleGraph.Walk.isPath_mapLe (h := hle) (p := p.val)).mpr p.property, ?_⟩
    intro hmem
    have hm : s(a,b) ∈ p.val.edges := by
      change s(a,b) ∈ (p.val.mapLe hle).edges at hmem
      simpa only [SimpleGraph.Walk.edges_mapLe_eq_edges] using hmem
    exact hnot (p.val.adj_of_mem_edges hm)
  · change d a b + walkWeight d p' = d a b
    change d a b + walkWeight d (p.val.mapLe hle) = d a b
    simp [walkWeight_eq_zero_on_subgraph d hzero p.val]


/-- Algebraic form of Lemma 3.3: a skew integral edge weighting with zero
periods on the short generators of the binary cycle space is a gradient.
No assumption on connectivity is needed. -/
theorem exists_integer_potential_of_binary_span
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (L : ℕ)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hz : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight d p = 0) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  obtain ⟨F, hFG, hF, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  obtain ⟨q, hq⟩ := exists_integer_potential_of_acyclic hF d (fun a b h => hs a b (hFG h))
  let valid (δ : V → V → ℤ) : Prop :=
    (∀ a b, G.Adj a b → δ b a = -δ a b) ∧
    (∀ a b, F.Adj a b → δ a b = 0) ∧
    (∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight δ p = 0)
  have heven (δ : V → V → ℤ) (hv : valid δ) (a b : V) (hab : G.Adj a b) :
      (2 : ℤ) ∣ δ a b := by
    by_cases h : F.Adj a b
    · rw [hv.2.1 a b h]
      exact dvd_zero 2
    · obtain ⟨p, hp, hw⟩ := off_forest_edge_period hFG hr δ hv.2.1 hab h
      have hm := cycle_period_modTwo_eq_zero L hspan δ hv.1 hv.2.2 p hp
      rw [hw] at hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (δ a b) 2).mp hm
  let S : Set ℤ := {x | ∃ (δ : V → V → ℤ), valid δ ∧ ∃ a b, G.Adj a b ∧ x = δ a b}
  have hhalve (x : ℤ) (hx : x ∈ S) : ∃ y ∈ S, x = 2 * y := by
    obtain ⟨δ, hv, a, b, hab, hx⟩ := hx
    let e (u v : V) := δ u v / 2
    have hd (u v : V) (huv : G.Adj u v) : δ u v = 2 * e u v := by
      have hh := heven δ hv u v huv
      dsimp [e]
      omega
    have hw {u v : V} (p : G.Walk u v) : walkWeight δ p = 2 * walkWeight e p := by
      induction p with
      | nil => rfl
      | cons huv _ ih => simp only [walkWeight, hd _ _ huv, ih, mul_add]
    have hvalid : valid e := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v huv
        have h1 := hd u v huv
        have h2 := hd v u huv.symm
        have h3 := hv.1 u v huv
        omega
      · intro u v huv
        have h1 := hd u v (hFG huv)
        have h0 := hv.2.1 u v huv
        omega
      · intro v p hp hl
        have h0 := hv.2.2 v p hp hl
        have he := hw p
        omega
    exact ⟨e a b, ⟨e, hvalid, a, b, hab, rfl⟩, hx.trans (hd a b hab)⟩
  let b (a z : V) := d a z - (q z - q a)
  have hb : valid b := by
    refine ⟨?_, ?_, ?_⟩
    · intro a z h
      dsimp [b]
      rw [hs a z h]
      omega
    · intro a z h
      dsimp [b]
      rw [hq a z h, sub_self]
    · have htel {a z : V} (p : G.Walk a z) :
          walkWeight b p = walkWeight d p - (q z - q a) := by
        induction p with
        | nil => simp [walkWeight]
        | cons _ _ ih => simp only [walkWeight, b, ih]; omega
      intro v p hp hl
      rw [htel p, hz v p hp hl, sub_self, sub_self]
  refine ⟨q, fun a z haz => ?_⟩
  have h0 : b a z = 0 :=
    integer_periods_zero_of_halving S hhalve _ ⟨b, hb, a, z, haz, rfl⟩
  dsimp [b] at h0
  omega


/-- Cycles of unrestricted length, using the same edge characteristic
vectors as the short generators. -/
def allCycleVectors {V : Type} (G : SimpleGraph V) : Set (Sym2 V → ZMod 2) :=
  {x | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ x = edgeIndicator p}

theorem shortest_spanning_length_attained {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    let L := sInf {L | Submodule.span (ZMod 2) (shortVectors G L) =
      Submodule.span (ZMod 2) (allCycleVectors G)}
    Submodule.span (ZMod 2) (shortVectors G L) = Submodule.span (ZMod 2) (allCycleVectors G) := by
  let S : Set ℕ := {L | Submodule.span (ZMod 2) (shortVectors G L) =
    Submodule.span (ZMod 2) (allCycleVectors G)}
  have heq : shortVectors G (Fintype.card (Sym2 V)) = allCycleVectors G := by
    ext x
    constructor
    · rintro ⟨v, p, hp, _, hvec⟩
      exact ⟨v, p, hp, hvec⟩
    · rintro ⟨v, p, hp, hvec⟩
      refine ⟨v, p, hp, ?_, hvec⟩
      rw [← p.length_edges]
      exact hp.isTrail.edges_nodup.length_le_card
  have hm : Fintype.card (Sym2 V) ∈ S := by
    change Submodule.span (ZMod 2) _ = Submodule.span (ZMod 2) _
    rw [heq]
  exact Nat.sInf_mem ⟨_, hm⟩

/-- Recover prescribed integer edge differences from a modular labeling. The
parameter L is only required to have all cycles in the span of its short
cycles, exactly the property that is attained by the formal cbl definition. -/
theorem integer_potential_of_modular_certificate {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Finset V) (L N : ℕ)
    (hN : 4 < N) (hL : 2 * L < N)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N))
    (β : V → V → ℤ)
    (hβsmall : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |β a b| ≤ 2)
    (hβ : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → c b - c a = (β a b : ZMod N)) :
    ∃ q : V → ℤ, ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → q b - q a = β a b := by
  obtain ⟨d, habs, hcast, hskew, hz⟩ := lift_modular_weight hN c hc
  obtain ⟨q, hq⟩ := exists_integer_potential_of_binary_span L hspan d hskew
    (fun v p _ hp => hz v p (by omega))
  refine ⟨q, ?_⟩
  intro a ha b hb h
  rw [hq a b h]
  exact small_representative_unique (N := N) (K := 2) (by omega) (habs a b h)
    (hβsmall a ha b hb h) ((hcast a b h).trans (hβ a ha b hb h))

end FPTFoundation.Metric42

open MetricMSO
open FPTFoundation.Metric42

private theorem arcEps_abs_le_one {V : Type} {G : SimpleGraph V}
    {s t : V} (P : G.Walk s t) (a b : V) : |arcEps P a b| ≤ 1 := by
  unfold arcEps
  split <;> try decide
  split <;> decide

private theorem arcBeta_abs_le_two {V : Type} {G : SimpleGraph V}
    {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v) (η : Bool) (a b : V) :
    |arcBeta η P Q a b| ≤ 2 := by
  have hp := abs_le.mp (arcEps_abs_le_one P a b)
  have hq := abs_le.mp (arcEps_abs_le_one Q a b)
  unfold arcBeta
  split <;> exact abs_le.mpr (by omega)

/-- Exact solution for the public MetricMSO Lemma 4.2 card. -/
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : IsGeodesicCycleSet G C) {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v)
    (hP : IsArc C P) (hQ : IsArc C Q) (N : ℕ) (hN : 4 < N) (hcbl : 2 * cbl G < N) :
    P.length = Q.length ↔ ∃ (η : Bool) (c : V → ZMod N),
      (∀ r z, G.Adj r z → ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c z - c r = (j : ZMod N)) ∧
      (∀ r ∈ C, ∀ z ∈ C, G.Adj r z → c z - c r = ((arcBeta η P Q r z : ℤ) : ZMod N)) := by
  have h41 := MetricMSO.lemma_4_1 G C hC.1 P Q hP hQ
  constructor
  · intro heq
    obtain ⟨η, q, hβ, hLip⟩ := h41.2 heq
    obtain ⟨x, p, _, hp, _⟩ := hC.1
    have hIso (a b : (C : Set V)) :
        (G.induce (C : Set V)).dist a b = G.dist a b :=
      hC.2 a a.property b b.property
    obtain ⟨c, hc, hcc⟩ := modular_certificate_of_cycle_potential C p hp hIso N
      (arcBeta η P Q) q hβ hLip
    exact ⟨η, c, hc, hcc⟩
  · rintro ⟨η, c, hc, hβ⟩
    have hsp : Submodule.span (ZMod 2) (shortVectors G (cbl G)) =
        Submodule.span (ZMod 2) (allCycleVectors G) :=
      shortest_spanning_length_attained G
    have hspan (a : V) (p : G.Walk a a) (hp : p.IsCycle) :
        edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G (cbl G)) := by
      rw [hsp]
      exact Submodule.subset_span ⟨a, p, hp, rfl⟩
    obtain ⟨q, hq⟩ := integer_potential_of_modular_certificate C (cbl G) N hN hcbl hspan
      c hc (arcBeta η P Q) (fun a _ b _ _ => arcBeta_abs_le_two P Q η a b) hβ
    exact h41.1.mpr ⟨η, q, hq⟩
