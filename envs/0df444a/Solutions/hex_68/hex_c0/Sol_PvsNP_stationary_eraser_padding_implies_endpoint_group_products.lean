-- Prove2me | solution 1 for PvsNP.stationary_eraser_padding_implies_endpoint_group_products
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:15.156999+00:00
-- url     : https://prove2.me/submissions/8db1a03d-16d0-4b17-9c99-038927d2ebef

import Definitions.hex_75.hex_09.Def_PvsNP_GroupBoundaryFluxInterface

set_option autoImplicit false

namespace PvsNP.GroupBoundaryFlux

universe u v w

variable {Vertex : Type u} {Edge : Type v} {G : Type w} [Group G]
variable {src dst : Edge → Vertex}

namespace Walk

theorem weight_const (background : G) {a b : Vertex} (path : Walk src dst a b) :
    path.weight (fun _ => background) = background ^ path.length := by
  induction path with
  | nil => simp [weight, length]
  | cons _ _ ih => simp [weight, length, ih, pow_succ']

theorem weight_append (label : Edge → G) {a b c : Vertex}
    (first : Walk src dst a b) (second : Walk src dst b c) :
    (first.append second).weight label = first.weight label * second.weight label := by
  induction first with
  | nil => simp [append, weight]
  | cons _ _ ih => simp [append, weight, ih, mul_assoc]

end Walk

/-- The interior terms of a spatial strip cancel in their natural order. -/
theorem spatial_telescoping (old next : Edge → G) (potential : Vertex → G)
    (law : localFlux (src := src) (dst := dst) old next potential)
    {a b : Vertex} (path : Walk src dst a b) :
    path.weight next = (potential a)⁻¹ * path.weight old * potential b := by
  induction path with
  | nil => simp [Walk.weight]
  | cons e rest ih =>
      simp only [Walk.weight, law e, ih]
      group

/-- One chosen return loop per vertex and routed loop per edge suffice. -/
theorem localFlux_iff_chosen_loop_conjugacy (old next : Edge → G) (root : Vertex)
    (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root) :
    (∃ potential : Vertex → G, localFlux (src := src) (dst := dst) old next potential) ↔
      ∃ g : G,
        (∀ a, let cycle := (outPath a).append (backPath a)
              cycle.weight next = g⁻¹ * cycle.weight old * g) ∧
        (∀ e, let cycle := ((outPath (src e)).append (Walk.single e)).append (backPath (dst e))
              cycle.weight next = g⁻¹ * cycle.weight old * g) := by
  constructor
  · rintro ⟨potential, law⟩
    refine ⟨potential root, ⟨?_, ?_⟩⟩
    · intro a
      exact spatial_telescoping old next potential law _
    · intro e
      exact spatial_telescoping old next potential law _
  · rintro ⟨g, hcVertex, hcEdge⟩
    let transport {a : Vertex} (path : Walk src dst root a) : G :=
      (path.weight old)⁻¹ * g * path.weight next
    have transport_eq {a : Vertex} (path : Walk src dst root a)
        (hc : (path.append (backPath a)).weight next =
          g⁻¹ * (path.append (backPath a)).weight old * g) :
        transport path = (backPath a).weight old * g * ((backPath a).weight next)⁻¹ := by
      simp only [Walk.weight_append] at hc
      calc
        transport path =
            (path.weight old)⁻¹ * g *
              (path.weight next * (backPath a).weight next) * ((backPath a).weight next)⁻¹ := by
          unfold transport
          group
        _ = (backPath a).weight old * g * ((backPath a).weight next)⁻¹ := by
          rw [hc]
          group
    refine ⟨fun a => transport (outPath a), ?_⟩
    intro e
    let throughEdge := (outPath (src e)).append (Walk.single e)
    have hsame : transport throughEdge = transport (outPath (dst e)) :=
      (transport_eq throughEdge (hcEdge e)).trans
        (transport_eq (outPath (dst e)) (hcVertex (dst e))).symm
    have hstep : transport throughEdge =
        (old e)⁻¹ * transport (outPath (src e)) * next e := by
      unfold throughEdge transport Walk.single
      simp only [Walk.weight_append, Walk.weight, mul_one]
      group
    calc
      next e = (transport (outPath (src e)))⁻¹ * old e *
          ((old e)⁻¹ * transport (outPath (src e)) * next e) := by group
      _ = (transport (outPath (src e)))⁻¹ * old e * transport (outPath (dst e)) := by
        rw [← hstep, hsame]

/-- It is enough to prove uniform conjugacy on cycles rooted at one vertex. -/
theorem localFlux_iff_rooted_conjugacy (old next : Edge → G) (root : Vertex)
    (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root) :
    (∃ potential : Vertex → G, localFlux (src := src) (dst := dst) old next potential) ↔
      ∃ g : G, ∀ cycle : Walk src dst root root,
        cycle.weight next = g⁻¹ * cycle.weight old * g := by
  constructor
  · rintro ⟨potential, law⟩
    exact ⟨potential root, fun cycle => spatial_telescoping old next potential law cycle⟩
  · rintro ⟨g, h⟩
    exact (localFlux_iff_chosen_loop_conjugacy old next root outPath backPath).mpr
      ⟨g, ⟨fun _ => h _, fun _ => h _⟩⟩

theorem endpoint_of_root_weight (label : Edge → G)
    (root : Vertex) (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root)
    (background : G)
    (cycles : ∀ cycle : Walk src dst root root, cycle.weight label = background ^ cycle.length) :
    ∃ potential : Vertex → G, ∀ {a b : Vertex} (path : Walk src dst a b),
      path.weight label = (potential a)⁻¹ * background ^ path.length * potential b := by
  have criterion := localFlux_iff_rooted_conjugacy (fun _ => background) label root outPath backPath
  have conjugacy : ∃ g : G, ∀ cycle : Walk src dst root root,
      cycle.weight label = g⁻¹ * cycle.weight (fun _ => background) * g := by
    refine ⟨1, fun cycle => ?_⟩
    simpa only [inv_one, one_mul, mul_one, Walk.weight_const] using cycles cycle
  obtain ⟨potential, law⟩ := criterion.mpr conjugacy
  exact ⟨potential, fun path => by
    simpa only [Walk.weight_const] using spatial_telescoping _ _ potential law path⟩

/-- If every background-padded cycle erases, the whole group valuation is endpoint data. -/
theorem erasing_padding_forces_endpoint_weights (label : Edge → G)
    (root : Vertex) (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root)
    (background : G) (period : ℕ) (positivePeriod : 0 < period)
    (periodOne : background ^ period = 1)
    (erases : ∀ (cycle : Walk src dst root root) (padding : ℕ), 0 < padding →
      ∃ q : G, cycle.weight label * background ^ padding =
        q⁻¹ * background ^ (cycle.length + padding) * q) :
    ∃ potential : Vertex → G, ∀ {a b : Vertex} (path : Walk src dst a b),
      path.weight label = (potential a)⁻¹ * background ^ path.length * potential b := by
  have cycles (cycle : Walk src dst root root) : cycle.weight label = background ^ cycle.length := by
    let full := period * (cycle.length + 1)
    let padding := full - cycle.length
    have large : cycle.length + 1 ≤ full := Nat.le_mul_of_pos_left _ positivePeriod
    have paddingPositive : 0 < padding := by omega
    have full_eq : cycle.length + padding = full := by omega
    have fullOne : background ^ (cycle.length + padding) = 1 := by
      rw [full_eq, show full = period * (cycle.length + 1) by rfl, pow_mul, periodOne, one_pow]
    obtain ⟨q, eq⟩ := erases cycle padding paddingPositive
    rw [fullOne, mul_one, inv_mul_cancel] at eq
    exact mul_right_cancel (eq.trans (by rw [← pow_add]; exact fullOne.symm))
  exact endpoint_of_root_weight label root outPath backPath background cycles

/-- A seam confined to the stationary background makes the finite-order assumption unnecessary. -/
theorem commuting_padding_forces_endpoint_weights (label : Edge → G)
    (root : Vertex) (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root)
    (background : G)
    (erases : ∀ cycle : Walk src dst root root, ∃ l r : ℕ, ∃ q : G, Commute q background ∧
      background ^ l * cycle.weight label * background ^ r =
        q⁻¹ * background ^ (l + cycle.length + r) * q) :
    ∃ potential : Vertex → G, ∀ {a b : Vertex} (path : Walk src dst a b),
      path.weight label = (potential a)⁻¹ * background ^ path.length * potential b := by
  apply endpoint_of_root_weight label root outPath backPath background
  intro cycle
  obtain ⟨l, r, q, commute, eq⟩ := erases cycle
  have commuted := (commute.pow_right (l + cycle.length + r)).eq.symm
  rw [mul_assoc (q⁻¹), commuted, ← mul_assoc (q⁻¹), inv_mul_cancel, one_mul,
    pow_add, pow_add] at eq
  exact mul_left_cancel (mul_right_cancel eq)

end PvsNP.GroupBoundaryFlux

open PvsNP.GroupBoundaryFlux

theorem solution {Vertex Edge G : Type} [Group G] {src dst : Edge → Vertex}
    (label : Edge → G) (root : Vertex)
    (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root)
    (background : G)
    (erases : ∀ cycle : Walk src dst root root, ∃ l r : ℕ, ∃ q : G, Commute q background ∧
      background ^ l * cycle.weight label * background ^ r =
        q⁻¹ * background ^ (l + cycle.length + r) * q) :
    ∃ potential : Vertex → G, ∀ {a b : Vertex} (path : Walk src dst a b),
      path.weight label = (potential a)⁻¹ * background ^ path.length * potential b := by
  exact commuting_padding_forces_endpoint_weights label root outPath backPath background erases
