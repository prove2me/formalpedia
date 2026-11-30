-- Prove2me | solution 1 for RSGPaper.EIGBipartite.lift_spec
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T22:30:40.556528+00:00
-- url     : https://prove2.me/submissions/39b1968e-ab35-4e28-b084-f064207c55bd

import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift

set_option autoImplicit false

namespace RSGPaper.EIGBipartite

open RSGRecognition

theorem bipartite {V : Type} (G : SimpleGraph V) (q : ℕ) : (graph G q).IsBipartite := by
  let side : Bool ≃ Fin 2 := finTwoEquiv.symm
  refine ⟨SimpleGraph.Coloring.mk (fun x => side x.2.2) ?_⟩
  intro x y edge
  exact side.injective.ne edge.1

private theorem bool_same_of_ne {a b c : Bool} (first : a ≠ c) (second : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem same_root_opposite_side {V : Type} {G : SimpleGraph V} {q : ℕ}
    {x y : Vertex V q} (root : x.1 = y.1) (side : x.2.2 ≠ y.2.2) : (graph G q).Adj x y :=
  ⟨side, Or.inl root⟩

private theorem reach_same_root {V : Type} {G : SimpleGraph V} {q : ℕ}
    {x y : Vertex V q} (root : x.1 = y.1) : (graph G q).Reachable x y := by
  by_cases side : x.2.2 = y.2.2
  · let z : Vertex V q := (x.1, x.2.1, !x.2.2)
    have different : x.2.2 ≠ z.2.2 := by
      change x.2.2 ≠ !x.2.2
      cases x.2.2 <;> decide
    have first : (graph G q).Adj x z := same_root_opposite_side rfl different
    have other : y.2.2 ≠ z.2.2 := fun equal => different (side.trans equal)
    have second : (graph G q).Adj z y := same_root_opposite_side root other.symm
    exact first.reachable.trans second.reachable
  · exact (same_root_opposite_side (G := G) root side).reachable

theorem connected {V : Type} {G : SimpleGraph V} {q : ℕ}
    (base : G.Connected) (positive : 0 < q) : (graph G q).Connected := by
  let k : Fin q := ⟨0, positive⟩
  let lift (x : V) : Vertex V q := (x, k, false)
  have projectEdge {x y : V} (edge : G.Adj x y) :
      (graph G q).Reachable (lift x) (lift y) := by
    let y' : Vertex V q := (y, k, true)
    have first : (graph G q).Adj (lift x) y' := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
    exact first.reachable.trans (reach_same_root rfl)
  have lifted (x y : V) : (graph G q).Reachable (lift x) (lift y) := by
    have path := base x y
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (projectEdge edge)
  obtain ⟨root⟩ := base.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨lift root, ?_⟩
  intro x
  exact (lifted root x.1).trans (reach_same_root rfl)

private def Common {V : Type} {q : ℕ} (G : SimpleGraph V) (x y : Vertex V q) :=
  {z : Vertex V q // (graph G q).Adj x z ∧ (graph G q).Adj y z}

private theorem common_card_map {V : Type} {q : ℕ} {G : SimpleGraph V}
    (f : GraphAut (graph G q)) (x y : Vertex V q) :
    Nat.card (Common G (f.val x) (f.val y)) = Nat.card (Common G x y) := by
  apply Eq.symm
  exact Nat.card_congr (Equiv.subtypeEquiv f.val (fun z =>
    ((f.property x z).and (f.property y z)).symm))

private theorem common_as_large_as_fiber {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (x y : Vertex V q) :
    q ≤ Nat.card (Common G x y) ↔ x.1 = y.1 ∧ x.2.2 = y.2.2 := by
  letI : Finite (Vertex V q) := inferInstanceAs (Finite (V × Fin q × Bool))
  letI : Finite (Common G x y) := Finite.of_injective Subtype.val Subtype.val_injective
  constructor
  · intro many
    have existsCommon : Nonempty (Common G x y) := by
      exact (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Common G x y))).1
    obtain ⟨a⟩ := existsCommon
    have side := bool_same_of_ne a.property.1.1 a.property.2.1
    refine ⟨?_, side⟩
    by_contra unequal
    let toBase (z : Common G x y) := z.val.1
    have injection : Function.Injective toBase := by
      intro z w sameBase
      apply Subtype.ext
      have sameSide := bool_same_of_ne z.property.1.1.symm w.property.1.1.symm
      have sameLabel : z.val.2.1 = w.val.2.1 := by
        by_cases same : x.1 = z.val.1
        · have h : y.1 ≠ z.val.1 := fun equal => unequal (same.trans equal.symm)
          have h' : y.1 ≠ w.val.1 := fun equal => h (equal.trans sameBase.symm)
          exact ((z.property.2.2.resolve_left h).1).symm.trans (w.property.2.2.resolve_left h').1
        · have h' : x.1 ≠ w.val.1 := fun equal => same (equal.trans sameBase.symm)
          exact ((z.property.1.2.resolve_left same).1).symm.trans (w.property.1.2.resolve_left h').1
      exact Prod.ext sameBase (Prod.ext sameLabel sameSide)
    have bound := Nat.card_le_card_of_injective toBase injection
    omega
  · rintro ⟨sameBase, sameSide⟩
    let common (i : Fin q) : Common G x y := by
      let z : Vertex V q := (x.1, i, !x.2.2)
      have opposite : x.2.2 ≠ z.2.2 := by
        change x.2.2 ≠ !x.2.2
        cases x.2.2 <;> decide
      exact ⟨z, same_root_opposite_side rfl opposite,
        same_root_opposite_side sameBase.symm (fun equal => opposite (sameSide.trans equal))⟩
    have injection : Function.Injective common := fun i j equal =>
      congrArg (fun w : Common G x y => w.val.2.1) equal
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective common injection

private theorem maps_same_half {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (f : GraphAut (graph G q)) (x y : Vertex V q)
    (sameBase : x.1 = y.1) (sameSide : x.2.2 = y.2.2) :
    (f.val x).1 = (f.val y).1 ∧ (f.val x).2.2 = (f.val y).2.2 := by
  apply (common_as_large_as_fiber large _ _).mp
  rw [common_card_map f]
  exact (common_as_large_as_fiber large x y).mpr ⟨sameBase, sameSide⟩

private theorem two_neighbors_force_root {V : Type} {G : SimpleGraph V} {q : ℕ} {x y z : Vertex V q}
    (sameBase : y.1 = z.1) (sameSide : y.2.2 = z.2.2) (different : y ≠ z)
    (a : (graph G q).Adj x y) (b : (graph G q).Adj x z) : x.1 = y.1 := by
  by_contra differentBase
  have differentOther : x.1 ≠ z.1 := fun h => differentBase (h.trans sameBase.symm)
  have label := (a.2.resolve_left differentBase).1.symm.trans (b.2.resolve_left differentOther).1
  exact different (Prod.ext sameBase (Prod.ext label sameSide))

private theorem exists_other_label {q : ℕ} (wide : 1 < q) (i : Fin q) : ∃ j : Fin q, i ≠ j := by
  let zero : Fin q := ⟨0, by omega⟩
  let one : Fin q := ⟨1, wide⟩
  by_cases equal : i = zero
  · exact ⟨one, fun same => Nat.zero_ne_one (congrArg Fin.val (equal.symm.trans same))⟩
  · exact ⟨zero, equal⟩

theorem maps_same_fiber {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (wide : 1 < q) (f : GraphAut (graph G q)) (x y : Vertex V q)
    (same : x.1 = y.1) : (f.val x).1 = (f.val y).1 := by
  by_cases sameSide : x.2.2 = y.2.2
  · exact (maps_same_half large f x y same sameSide).1
  · obtain ⟨k, distinct⟩ := exists_other_label wide y.2.1
    let z : Vertex V q := (y.1, k, y.2.2)
    have fDistinct : f.val y ≠ f.val z := f.val.injective.ne (fun h =>
      distinct (congrArg (fun a : Vertex V q => a.2.1) h))
    have fSame := maps_same_half large f y z rfl rfl
    exact two_neighbors_force_root fSame.1 fSame.2 fDistinct
      ((f.property x y).mpr (same_root_opposite_side same sameSide))
      ((f.property x z).mpr (same_root_opposite_side same sameSide))

section Projection

variable {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
variable (large : Nat.card V < q) (wide : 1 < q)

private def baseVertex (x : V) : Vertex V q := (x, ⟨0, by omega⟩, false)

private def projected (f : GraphAut (graph G q)) (x : V) : V :=
  (f.val (baseVertex wide x)).1

include large wide

private theorem projected_apply (f : GraphAut (graph G q)) (x : Vertex V q) :
    (f.val x).1 = projected wide f x.1 :=
  maps_same_fiber large wide f x (baseVertex wide x.1) rfl

private theorem projected_left_inv (f : GraphAut (graph G q)) :
    Function.LeftInverse (projected wide (f⁻¹)) (projected wide f) := by
  intro x
  have same := projected_apply large wide (f⁻¹) (f.val (baseVertex wide x))
  change (f.val.symm (f.val (baseVertex wide x))).1 = projected wide (f⁻¹) (projected wide f x) at same
  simpa only [Equiv.symm_apply_apply, baseVertex] using same.symm

private theorem projected_right_inv (f : GraphAut (graph G q)) :
    Function.RightInverse (projected wide (f⁻¹)) (projected wide f) := by
  intro x
  have h := projected_left_inv large wide (f⁻¹) x
  rwa [inv_inv] at h

private theorem projected_preserves (f : GraphAut (graph G q)) (x y : V) :
    G.Adj x y → G.Adj (projected wide f x) (projected wide f y) := by
  intro edge
  let x' := baseVertex wide x
  let y' : Vertex V q := (y, x'.2.1, true)
  have lifted : (graph G q).Adj x' y' := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
  have mapped := (f.property x' y').mpr lifted
  have distinct : (f.val x').1 ≠ (f.val y').1 := by
    rw [projected_apply large wide f x', projected_apply large wide f y']
    exact (projected_left_inv large wide f).injective.ne (G.ne_of_adj edge)
  have across := (mapped.2.resolve_left distinct).2
  rw [projected_apply large wide f x', projected_apply large wide f y'] at across
  exact across

/-- An automorphism of the bipartite lift induces an automorphism of the base. -/
def project : GraphAut (graph G q) →* GraphAut G where
  toFun f :=
    ⟨⟨projected wide f, projected wide (f⁻¹), projected_left_inv large wide f, projected_right_inv large wide f⟩,
      fun x y => ⟨fun mapped => by
        have h := projected_preserves large wide (f⁻¹) _ _ mapped
        change G.Adj (projected wide (f⁻¹) (projected wide f x))
          (projected wide (f⁻¹) (projected wide f y)) at h
        rw [projected_left_inv large wide f x, projected_left_inv large wide f y] at h
        exact h, projected_preserves large wide f x y⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (f.val (g.val (baseVertex wide x))).1 = projected wide f (projected wide g x)
    exact projected_apply large wide f (g.val (baseVertex wide x))

@[simp] theorem project_apply (f : GraphAut (graph G q)) (x : Vertex V q) :
    (project large wide f).val x.1 = (f.val x).1 :=
  (projected_apply large wide f x).symm

end Projection

section Lift

variable {V : Type} {G : SimpleGraph V} {q : ℕ}

/-- Independent base, label and side automorphisms of the bipartite lift. -/
def lift : GraphAut G × Equiv.Perm (Fin q) × Equiv.Perm Bool →* GraphAut (graph G q) where
  toFun p := ⟨p.1.val.prodCongr (p.2.1.prodCongr p.2.2), by
    intro x y
    change (p.2.2 x.2.2 ≠ p.2.2 y.2.2 ∧
      (p.1.val x.1 = p.1.val y.1 ∨ (p.2.1 x.2.1 = p.2.1 y.2.1 ∧ G.Adj (p.1.val x.1) (p.1.val y.1)))) ↔
        x.2.2 ≠ y.2.2 ∧ (x.1 = y.1 ∨ (x.2.1 = y.2.1 ∧ G.Adj x.1 y.1))
    simp only [ne_eq, p.2.2.injective.eq_iff, p.1.val.injective.eq_iff, p.2.1.injective.eq_iff,
      p.1.property x.1 y.1]⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

@[simp] theorem lift_apply (f : GraphAut G) (labels : Equiv.Perm (Fin q)) (sides : Equiv.Perm Bool)
    (x : Vertex V q) : (lift (f, labels, sides)).val x = (f.val x.1, labels x.2.1, sides x.2.2) := rfl

theorem vertexTransitive (transitive : IsVertexTransitive G) : IsVertexTransitive (graph G q) := by
  classical
  rintro ⟨x, i, b⟩ ⟨y, j, c⟩
  obtain ⟨f, sends⟩ := transitive x y
  refine ⟨lift (f, Equiv.swap i j, Equiv.swap b c), ?_⟩
  simp [sends]

theorem edge_exchange_iff {A : Type} (H : SimpleGraph A) :
    IsEIG H ↔ ∀ x y, H.Adj x y →
      ∃ f : GraphAut H, f * f = 1 ∧ f.val x = y ∧ f.val y = x := by
  constructor
  · intro eig x y edge
    obtain ⟨f, square, _, exchanges⟩ := eig ⟨s(x, y), edge⟩
    exact ⟨f, square, exchanges x y rfl⟩
  · intro exchanges a
    obtain ⟨x, y, rep⟩ : ∃ x y, a.val = s(x, y) :=
      a.val.inductionOn fun x y => ⟨x, y, rfl⟩
    have edge : H.Adj x y := by
      have h := a.property
      rwa [rep] at h
    obtain ⟨f, square, forward, backward⟩ := exchanges x y edge
    refine ⟨f, square, ?_, ?_⟩
    · intro identity
      have fixed := congrArg (fun g : GraphAut H => g.val x) identity
      exact (H.ne_of_adj edge) (fixed.symm.trans forward)
    · intro u v same
      rw [rep] at same
      rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨forward, backward⟩
      · exact ⟨backward, forward⟩

private theorem swap_cross (b c : Bool) (different : b ≠ c) :
    Equiv.swap false true b = c ∧ Equiv.swap false true c = b := by
  cases b <;> cases c <;> simp_all

private theorem lift_exchange_of_power (x y : Vertex V q) (f : GraphAut G)
    (labels : Equiv.Perm (Fin q)) (sides : Equiv.Perm Bool)
    (send : f.val x.1 = y.1) (sendBack : f.val y.1 = x.1)
    (label : labels x.2.1 = y.2.1) (labelBack : labels y.2.1 = x.2.1)
    (side : sides x.2.2 = y.2.2) (sideBack : sides y.2.2 = x.2.2)
    (m : ℕ) (fPower : f ^ m = 1) (labelPower : labels ^ m = 1) (sidePower : sides ^ m = 1) :
    ∃ g : GraphAut (graph G q), g.val x = y ∧ g.val y = x ∧ g ^ m = 1 := by
  refine ⟨lift (f, labels, sides), ?_, ?_, ?_⟩
  · exact Prod.ext send (Prod.ext label side)
  · exact Prod.ext sendBack (Prod.ext labelBack sideBack)
  · change lift (f, labels, sides) ^ m = 1
    rw [← map_pow, show (f, labels, sides) ^ m = 1 from Prod.ext fPower (Prod.ext labelPower sidePower), map_one]

private theorem swap_pow_even {A : Type} [DecidableEq A] (a b : A) (m : ℕ) :
    (Equiv.swap a b) ^ (2 * m) = 1 := by
  rw [pow_mul, pow_two]
  simp

theorem exchanges_of_power (m : ℕ)
    (base : ∀ x y, G.Adj x y → ∃ f : GraphAut G, f.val x = y ∧ f.val y = x ∧ f ^ (2 * m) = 1) :
    ∀ x y, (graph G q).Adj x y →
      ∃ g : GraphAut (graph G q), g.val x = y ∧ g.val y = x ∧ g ^ (2 * m) = 1 := by
  intro x y edge
  obtain ⟨side, sideBack⟩ := swap_cross _ _ edge.1
  have sides := swap_pow_even false true m
  rcases edge.2 with same | ⟨label, h⟩
  · exact lift_exchange_of_power x y 1 (Equiv.swap x.2.1 y.2.1) (Equiv.swap false true)
      same same.symm (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) side sideBack
      (2 * m) (one_pow _) (swap_pow_even _ _ _) sides
  · obtain ⟨f, send, sendBack, power⟩ := base _ _ h
    exact lift_exchange_of_power x y f 1 (Equiv.swap false true)
      send sendBack label label.symm side sideBack (2 * m) power (one_pow _) sides

theorem isEIG_of_isEIG (eig : IsEIG G) : IsEIG (graph G q) := by
  apply (edge_exchange_iff _).mpr
  have lifts := exchanges_of_power (G := G) (q := q) 1 (fun x y h => by
    obtain ⟨f, square, a, b⟩ := (edge_exchange_iff G).mp eig x y h
    exact ⟨f, a, b, by simpa only [Nat.mul_one, pow_two] using square⟩)
  intro x y edge
  obtain ⟨f, send, sendBack, power⟩ := lifts x y edge
  exact ⟨f, by simpa only [Nat.mul_one, pow_two] using power, send, sendBack⟩

end Lift

theorem isEIG_iff {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (wide : 1 < q) : IsEIG (graph G q) ↔ IsEIG G := by
  refine ⟨?_, isEIG_of_isEIG⟩
  intro eig
  apply (edge_exchange_iff G).mpr
  intro x y edge
  let u : Vertex V q := baseVertex wide x
  let v : Vertex V q := (y, u.2.1, true)
  have across : (graph G q).Adj u v := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
  obtain ⟨f, square, forward, backward⟩ := (edge_exchange_iff _).mp eig u v across
  let g := project large wide f
  refine ⟨g, ?_, ?_, ?_⟩
  · change project large wide f * project large wide f = 1
    rw [← map_mul, square, map_one]
  · change (project large wide f).val u.1 = v.1
    rw [project_apply, forward]
  · change (project large wide f).val v.1 = u.1
    rw [project_apply, backward]

private theorem distinguish_same_side {V : Type} {G : SimpleGraph V} {q : ℕ}
    (neighbor : ∀ x : V, ∃ y, G.Adj x y) (wide : 1 < q) (x y : Vertex V q)
    (side : x.2.2 = y.2.2) (distinct : x ≠ y) :
    ∃ z, (graph G q).Adj x z ∧ ¬ (graph G q).Adj y z := by
  have opposite : x.2.2 ≠ !x.2.2 := by cases x.2.2 <;> decide
  by_cases sameBase : x.1 = y.1
  · obtain ⟨v, edge⟩ := neighbor x.1
    let z : Vertex V q := (v, x.2.1, !x.2.2)
    have notSameLabel : y.2.1 ≠ x.2.1 := fun sameLabel =>
      distinct (Prod.ext sameBase (Prod.ext sameLabel.symm side))
    refine ⟨z, ⟨opposite, Or.inr ⟨rfl, edge⟩⟩, fun adjacent => ?_⟩
    rcases adjacent.2 with same | ⟨label, _⟩
    · exact G.ne_of_adj edge (sameBase.trans same)
    · exact notSameLabel label
  · obtain ⟨i, label⟩ := exists_other_label wide y.2.1
    let z : Vertex V q := (x.1, i, !x.2.2)
    refine ⟨z, same_root_opposite_side rfl opposite, fun adjacent => ?_⟩
    rcases adjacent.2 with same | ⟨sameLabel, _⟩
    · exact sameBase same.symm
    · exact label sameLabel

theorem noNontrivialModule {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {q : ℕ} (connectedBase : G.Connected) (wide : 1 < q) : NoNontrivialModule (graph G q) := by
  intro M module
  classical
  by_cases nonempty : M.Nonempty
  · obtain ⟨root, inModule⟩ := nonempty
    by_cases opposite : ∃ y ∈ M, y.2.2 ≠ root.2.2
    · obtain ⟨y, yMem, otherSide⟩ := opposite
      have stays {a b : Vertex V q} (edge : (graph G q).Adj a b) (inside : a ∈ M) : b ∈ M := by
        by_contra outside
        obtain seesAll | seesNone := module b outside
        · have first := seesAll root inModule
          have second := seesAll y yMem
          exact otherSide (bool_same_of_ne second.1.symm first.1.symm)
        · exact seesNone a inside ((graph G q).adj_symm edge)
      right
      apply Set.eq_univ_of_forall
      intro z
      have route := connected connectedBase (by omega : 0 < q) root z
      rw [SimpleGraph.reachable_eq_reflTransGen] at route
      induction route with
      | refl => exact inModule
      | tail _ next ih => exact stays next ih
    · left
      have sameSide (x : Vertex V q) (mem : x ∈ M) : x.2.2 = root.2.2 := by
        by_contra unequal
        exact opposite ⟨x, mem, unequal⟩
      apply (Set.ncard_le_one_iff_subsingleton).2
      intro x inX y inY
      by_contra distinct
      obtain ⟨z, xAdj, yAdj⟩ := distinguish_same_side connectedBase.preconnected.exists_adj_of_nontrivial
        wide x y ((sameSide x inX).trans (sameSide y inY).symm) distinct
      have outside : z ∉ M := fun mem => xAdj.1 ((sameSide x inX).trans (sameSide z mem).symm)
      obtain seesAll | seesNone := module z outside
      · exact yAdj ((graph G q).adj_symm (seesAll y inY))
      · exact seesNone x inX ((graph G q).adj_symm xAdj)
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp nonempty, Set.ncard_empty]
    decide

theorem lift_spec {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let H := graph G (Nat.card V + 1)
    H.Connected ∧ H.IsBipartite ∧ NoNontrivialModule H ∧
      (IsVertexTransitive G → IsVertexTransitive H) ∧ (IsEIG H ↔ IsEIG G) ∧
      ((∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) →
       (∀ u v, H.Adj u v → ∃ f : GraphAut H, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)) := by
  have wide : 1 < Nat.card V + 1 := by have h : 0 < Nat.card V := Nat.card_pos; omega
  exact ⟨connected hG (by omega), bipartite G _, noNontrivialModule hG wide,
    vertexTransitive, isEIG_iff (Nat.lt_succ_self _) wide, exchanges_of_power 2⟩

end RSGPaper.EIGBipartite

open RSGRecognition RSGPaper RSGPaper.EIGBipartite

theorem solution {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let H := graph G (Nat.card V + 1)
    H.Connected ∧ H.IsBipartite ∧ NoNontrivialModule H ∧
      (IsVertexTransitive G → IsVertexTransitive H) ∧ (IsEIG H ↔ IsEIG G) ∧
      ((∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) →
       (∀ u v, H.Adj u v → ∃ f : GraphAut H, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)) :=
  lift_spec hG
