-- Prove2me | solution 1 for RSGPaper.ColorRemovalExistence.finite_color_removal_with_action
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:20:15.944458+00:00
-- url     : https://prove2.me/submissions/69626ed0-bffa-428e-a1ea-c7fffcff0d7e

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

def common (S : Finset (Pos t)) (x y : Pos t) : ℕ :=
  (Finset.univ.filter (fun z => x + z ∈ S ∧ y + z ∈ S)).card

theorem common_overlap (S : Finset (Pos t)) (x y : Pos t) :
    common S x y = overlap S (x + y) := by
  unfold common overlap
  let shift (z : Pos t) := x + z
  have combined (z : Pos t) : (x + z) + (x + y) = y + z := by
    calc
      _ = (x + x) + (y + z) := by abel
      _ = _ := by rw [add_self, zero_add]
  apply Finset.card_bij (fun z _ => shift z)
  · intro z hz
    obtain ⟨_, u, v⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨u, by simpa only [shift, combined] using v⟩
  · intro z _ z' _ eq
    exact add_left_cancel eq
  · intro z hz
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hz
    refine ⟨shift z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, cancel_twice x z⟩
    · simpa only [shift, cancel_twice] using u
    · have hv : y + (x + z) = z + (x + y) := by abel
      exact hv.symm ▸ v

def Preserves (S : Finset (Pos t)) (g h : Equiv.Perm (Pos t)) : Prop :=
  ∀ x y, g x + h y ∈ S ↔ x + y ∈ S

theorem preserve_symm {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)} (pres : Preserves S g h) :
    Preserves S h g := by
  intro y x
  simpa only [add_comm (h y) (g x), add_comm y x] using pres x y

theorem preserve_common {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)} (pres : Preserves S g h)
    (x y : Pos t) : common S (g x) (g y) = common S x y := by
  unfold common
  symm
  apply Finset.card_bij (fun z _ => h z)
  · intro z hz
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pres x z).mpr a, (pres y z).mpr b⟩
  · intro z _ z' _ eq
    exact h.injective eq
  · intro z hz
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hz
    refine ⟨h.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, h.apply_symm_apply z⟩
    · apply (pres x (h.symm z)).mp
      rwa [h.apply_symm_apply]
    · apply (pres y (h.symm z)).mp
      rwa [h.apply_symm_apply]

theorem commutes_basis {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)}
    (pres : Preserves S g h) (iso : IsolatedDirections S) (j : Fin t) (x : Pos t) :
    g (x + basisDir j) = g x + basisDir j := by
  have card := preserve_common pres x (x + basisDir j)
  rw [common_overlap, common_overlap, cancel_twice] at card
  have difference := iso j _ card
  calc
    g (x + basisDir j) = g x + (g x + g (x + basisDir j)) := (cancel_twice _ _).symm
    _ = _ := by rw [difference]

theorem translation_of_commutes {g : Equiv.Perm (Pos t)}
    (step : ∀ (j : Fin t) (x : Pos t), g (x + basisDir j) = g x + basisDir j) :
    ∀ x, g x = x + g 0 := by
  let stable : Submodule (ZMod 2) (Pos t) :=
    { carrier := { a | ∀ x, g (x + a) = g x + a }
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb x
        rw [← add_assoc, hb, ha, add_assoc]
      smul_mem' := by
        intro c a ha
        have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases bit c with rfl | rfl
        · simp
        · simpa only [one_smul] using ha }
  have all (a : Pos t) : a ∈ stable := by
    have total : (∑ j : Fin t, a j • basisDir j) = a := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [basisDir]
      · intro j _ ne
        simp [basisDir, Pi.single_eq_of_ne ne.symm]
      · simp
    rw [← total]
    exact Submodule.sum_mem stable (fun j _ => stable.smul_mem _ (step j))
  intro x
  have hx : ∀ y, g (y + x) = g y + x := all x
  simpa only [zero_add, add_comm (g 0) x] using hx 0

theorem common_translation {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)}
    (pres : Preserves S g h) (isolated : IsolatedDirections S)
    (period : ∀ a, (∀ x, x + a ∈ S ↔ x ∈ S) → a = 0) :
    ∃ a : Pos t, (∀ x, g x = x + a) ∧ ∀ y, h y = y + a := by
  have left := translation_of_commutes (commutes_basis pres isolated)
  have right := translation_of_commutes (commutes_basis (preserve_symm pres) isolated)
  have eq : g 0 + h 0 = 0 := period _ (fun x => by
    have relation := pres x 0
    rw [left x, add_assoc, add_zero] at relation
    exact relation)
  have same : h 0 = g 0 := by
    rw [← cancel_twice (g 0) (h 0), eq, add_zero]
  exact ⟨g 0, left, fun y => (right y).trans (congrArg (y + ·) same)⟩

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalGraph

open RSGRecognition
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ}

def point (f : Fiber U) (p : Pos t) : Vertex U t := (f.1,f.2,p)

theorem opposite_same {x y : Vertex U t} (h : opposite x = opposite y) : fiber x = fiber y := by
  apply Prod.ext
  · have base : x.1 = y.1 := congrArg (fun f : Fiber U => f.1) h
    exact base
  · have sides : (!x.2.1) = (!y.2.1) := congrArg (fun f : Fiber U => f.2) h
    change x.2.1 = y.2.1
    simpa only [Bool.not_not] using congrArg (!·) sides

theorem graph_point_adj (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) (z : Pos t) :
    (graph B S).Adj x (point f z) ↔
      f = opposite x ∨ (x.2.1 = f.2 ∧ ∃ i, B.color x.1 f.1 = some i ∧ x.2.2 + z ∈ S i) :=
  Iff.rfl

variable [Fintype U]

noncomputable def neighborSlice (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) : Finset (Pos t) := by
  classical
  exact Finset.univ.filter fun z => (graph B S).Adj x (point f z)

theorem neighborSlice_mem (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) (z : Pos t) :
    z ∈ neighborSlice B S x f ↔ (graph B S).Adj x (point f z) := by
  classical
  simp [neighborSlice]

theorem external_bound (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (x : Vertex U t) (f : Fiber U) (outside : f ≠ opposite x) :
    (neighborSlice B S x f).card ≤ M := by
  classical
  cases col : B.color x.1 f.1 with
  | none =>
    have empty : neighborSlice B S x f = ∅ := by
      ext z
      simp [neighborSlice_mem, graph_point_adj, outside, col]
    simp [empty]
  | some i =>
    let translate : Pos t ↪ Pos t := ⟨fun z => x.2.2 + z, fun _ _ h => add_left_cancel h⟩
    have sub : (neighborSlice B S x f).map translate ⊆ S i := by
      intro z inside
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp inside
      have law := (graph_point_adj B S x f p).mp ((neighborSlice_mem B S x f p).mp hp)
      rcases law.resolve_left outside with ⟨_,i',eq,labels⟩
      have same : i = i' := Option.some.inj (col.symm.trans eq)
      change x.2.2 + p ∈ S i
      rwa [← same] at labels
    have card := (Finset.card_le_card sub).trans (sizes i)
    rwa [Finset.card_map] at card

noncomputable def common (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x y : Vertex U t) : Finset (Vertex U t) := by
  classical
  exact Finset.univ.filter fun z => (graph B S).Adj x z ∧ (graph B S).Adj y z

noncomputable def commonSlice (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x y : Vertex U t) (f : Fiber U) : Finset (Pos t) :=
  neighborSlice B S x f ∩ neighborSlice B S y f

theorem common_mem (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y z : Vertex U t) :
    z ∈ common B S x y ↔ (graph B S).Adj x z ∧ (graph B S).Adj y z := by
  classical
  simp [common]

theorem commonSlice_mem (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t)
    (f : Fiber U) (p : Pos t) :
    p ∈ commonSlice B S x y f ↔ point f p ∈ common B S x y := by
  classical
  simp only [commonSlice, Finset.mem_inter, neighborSlice_mem, common_mem]

noncomputable def sliceEquiv (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) :
    (↥(common B S x y)) ≃ (Σ f : Fiber U, ↥(commonSlice B S x y f)) where
  toFun v := ⟨fiber v.val, ⟨v.val.2.2, (commonSlice_mem B S x y _ _).mpr v.property⟩⟩
  invFun v := ⟨point v.1 v.2.val, (commonSlice_mem B S x y _ _).mp v.2.property⟩
  left_inv v := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨u,s⟩,⟨p,h⟩⟩
    rfl

theorem common_card (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) :
    (common B S x y).card = ∑ f : Fiber U, (commonSlice B S x y f).card := by
  classical
  simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_congr (sliceEquiv B S x y)

theorem different_bound (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (x y : Vertex U t) (different : fiber x ≠ fiber y) :
    (common B S x y).card ≤ 2 * Fintype.card U * M := by
  classical
  rw [common_card]
  have per (f : Fiber U) : (commonSlice B S x y f).card ≤ M := by
    by_cases same : f = opposite x
    · have notY : f ≠ opposite y := fun hh => different (opposite_same (same.symm.trans hh))
      exact (Finset.card_le_card Finset.inter_subset_right).trans (external_bound B S M sizes y f notY)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (external_bound B S M sizes x f same)
  calc
    _ ≤ ∑ _ : Fiber U, M := Finset.sum_le_sum fun f _ => per f
    _ = _ := by simp [Fiber, Fintype.card_prod, Nat.mul_left_comm, Nat.mul_comm]

theorem same_lower (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t)
    (same : fiber x = fiber y) : Fintype.card (Pos t) ≤ (common B S x y).card := by
  classical
  have base : x.1 = y.1 := congrArg (fun f : Fiber U => f.1) same
  have side : (!x.2.1) = (!y.2.1) := congrArg (fun f : Fiber U => !f.2) same
  have opp : opposite x = opposite y := Prod.ext base side
  have all : ∀ p : Pos t, point (opposite x) p ∈ common B S x y := by
    intro p
    exact (common_mem B S x y _).mpr ⟨Or.inl rfl, Or.inl opp⟩
  have inj : Function.Injective (fun p : Pos t => (⟨point (opposite x) p, all p⟩ : ↥(common B S x y))) :=
    fun a b eq => congrArg (fun v : ↥(common B S x y) => v.val.2.2) eq
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem intrinsic (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (x y : Vertex U t) : fiber x = fiber y ↔ Fintype.card (Pos t) ≤ (common B S x y).card := by
  constructor
  · exact same_lower B S x y
  · intro large
    by_contra different
    exact (not_le_of_gt gap) (large.trans (different_bound B S M sizes x y different))

theorem common_preserved (B : Palette U c) (S : Fin c → Finset (Pos t))
    (g : GraphAut (graph B S)) (x y : Vertex U t) :
    (common B S (g.val x) (g.val y)).card = (common B S x y).card := by
  classical
  let equiv : ↥(common B S (g.val x) (g.val y)) ≃ ↥(common B S x y) :=
    g.val.symm.subtypeEquiv fun z => by
      rw [common_mem, common_mem]
      have left := g.property x (g.val.symm z)
      have right := g.property y (g.val.symm z)
      rw [g.val.apply_symm_apply] at left right
      exact and_congr left right
  simpa only [Fintype.card_coe] using Fintype.card_congr equiv

theorem fiber_preserved (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (g : GraphAut (graph B S)) (x y : Vertex U t) :
    fiber (g.val x) = fiber (g.val y) ↔ fiber x = fiber y := by
  rw [intrinsic B S M sizes gap, intrinsic B S M sizes gap, common_preserved]

end RSGPaper.ColorRemovalGraph

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalFibers

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def flip (f : Fiber U) : Fiber U := (f.1,!f.2)

def rep (f : Fiber U) : Vertex U t := point f 0

include gap in
theorem label_room (f : Fiber U) : M < Fintype.card (Pos t) := by
  have pos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨f.1⟩
  have first : M ≤ 2 * Fintype.card U * M := by
    simpa only [one_mul] using Nat.mul_le_mul_right M (by omega : 1 ≤ 2 * Fintype.card U)
  exact first.trans_lt gap

def completeBetween (f f' : Fiber U) : Prop :=
  ∀ x y : Pos t, (graph B S).Adj (point f x) (point f' y)

include sizes gap in
theorem complete_iff (f f' : Fiber U) : completeBetween B S f f' ↔ f' = flip f := by
  constructor
  · intro h
    by_contra different
    have outside : f' ≠ opposite (rep (t := t) f) := different
    have bound := external_bound B S M sizes (rep f) f' outside
    have whole : neighborSlice B S (rep f) f' = Finset.univ := by
      classical
      ext p
      simp only [neighborSlice_mem, Finset.mem_univ, iff_true]
      exact h 0 p
    rw [whole, Finset.card_univ] at bound
    exact (not_le_of_gt (label_room (t := t) M gap f)) bound
  · intro same x y
    exact Or.inl same

def fiberMap (g : GraphAut (graph B S)) (f : Fiber U) : Fiber U := fiber (g.val (rep f))

include sizes gap in
theorem map_fiber (g : GraphAut (graph B S)) (x : Vertex U t) :
    fiberMap B S g (fiber x) = fiber (g.val x) := by
  apply (fiber_preserved B S M sizes gap g _ _).mpr
  rfl

include sizes gap in
theorem fiberMap_inv (g : GraphAut (graph B S)) (f : Fiber U) :
    fiberMap B S g⁻¹ (fiberMap B S g f) = f := by
  change fiberMap B S g⁻¹ (fiber (g.val (rep f))) = f
  rw [map_fiber B S M sizes gap]
  change fiber (g.val.symm (g.val (rep f))) = f
  rw [Equiv.symm_apply_apply]
  rfl

include sizes gap in
theorem fiberMap_complete (g : GraphAut (graph B S)) (f f' : Fiber U)
    (all : completeBetween B S f f') :
    completeBetween B S (fiberMap B S g f) (fiberMap B S g f') := by
  intro x y
  let a := point (fiberMap B S g f) x
  let b := point (fiberMap B S g f') y
  have first : fiber (g.val.symm a) = f := by
    change fiber ((g⁻¹ : GraphAut (graph B S)).val a) = f
    rw [← map_fiber B S M sizes gap]
    change fiberMap B S g⁻¹ (fiberMap B S g f) = f
    exact fiberMap_inv B S M sizes gap g f
  have second : fiber (g.val.symm b) = f' := by
    change fiber ((g⁻¹ : GraphAut (graph B S)).val b) = f'
    rw [← map_fiber B S M sizes gap]
    change fiberMap B S g⁻¹ (fiberMap B S g f') = f'
    exact fiberMap_inv B S M sizes gap g f'
  have xshape : g.val.symm a = point f (g.val.symm a).2.2 := by
    rw [← first]
    rfl
  have yshape : g.val.symm b = point f' (g.val.symm b).2.2 := by
    rw [← second]
    rfl
  have rel := g.property (g.val.symm a) (g.val.symm b)
  rw [g.val.apply_symm_apply, g.val.apply_symm_apply] at rel
  apply rel.mpr
  rw [xshape,yshape]
  exact all _ _

include sizes gap in
theorem fiberMap_flip (g : GraphAut (graph B S)) (f : Fiber U) :
    fiberMap B S g (flip f) = flip (fiberMap B S g f) :=
  (complete_iff B S M sizes gap _ _).mp
    (fiberMap_complete B S M sizes gap g _ _ ((complete_iff B S M sizes gap f (flip f)).mpr rfl))

def baseMap (g : GraphAut (graph B S)) (u : U) : U :=
  (fiberMap B S g (u,false)).1

def sideFlag (g : GraphAut (graph B S)) (u : U) : Bool :=
  (fiberMap B S g (u,false)).2

include sizes gap in
theorem fiberMap_decompose (g : GraphAut (graph B S)) (u : U) (side : Bool) :
    fiberMap B S g (u,side) = (baseMap B S g u, side ^^ sideFlag B S g u) := by
  cases side with
  | false => simp [baseMap, sideFlag]
  | true =>
    rw [show (u,true) = flip (u,false) from rfl, fiberMap_flip B S M sizes gap g]
    simp [flip, baseMap, sideFlag]

include sizes gap in
theorem baseMap_inv (g : GraphAut (graph B S)) (u : U) :
    baseMap B S g⁻¹ (baseMap B S g u) = u := by
  have roots := fiberMap_inv B S M sizes gap g (u,false)
  rw [fiberMap_decompose B S M sizes gap g u false,
    fiberMap_decompose B S M sizes gap g⁻¹] at roots
  exact congrArg (fun f : Fiber U => f.1) roots

include sizes gap in
def basePerm (g : GraphAut (graph B S)) : Equiv.Perm U where
  toFun := baseMap B S g
  invFun := baseMap B S g⁻¹
  left_inv := baseMap_inv B S M sizes gap g
  right_inv u := by simpa only [inv_inv] using baseMap_inv B S M sizes gap g⁻¹ u

end RSGPaper.ColorRemovalFibers

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalProjection

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalFibers
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def labelMap (g : GraphAut (graph B S)) (f : Fiber U) (x : Pos t) : Pos t :=
  (g.val (point f x)).2.2

include sizes gap in
theorem image_point (g : GraphAut (graph B S)) (f : Fiber U) (x : Pos t) :
    g.val (point f x) = point (fiberMap B S g f) (labelMap B S g f x) := by
  have h := map_fiber B S M sizes gap g (point f x)
  change fiberMap B S g f = _ at h
  rw [h]
  rfl

include sizes gap in
theorem labelMap_injective (g : GraphAut (graph B S)) (f : Fiber U) :
    Function.Injective (labelMap B S g f) := by
  intro x y same
  have vertices : g.val (point f x) = g.val (point f y) := by
    rw [image_point B S M sizes gap, image_point B S M sizes gap, same]
  exact congrArg (fun q : Vertex U t => q.2.2) (g.val.injective vertices)

noncomputable def labelPerm (g : GraphAut (graph B S)) (f : Fiber U) : Equiv.Perm (Pos t) :=
  Equiv.ofBijective (labelMap B S g f) ⟨labelMap_injective B S M sizes gap g f,
    Finite.surjective_of_injective (labelMap_injective B S M sizes gap g f)⟩

include sizes gap in
theorem neighbor_card_preserved (g : GraphAut (graph B S)) (x : Vertex U t) (f : Fiber U) :
    (neighborSlice B S x f).card = (neighborSlice B S (g.val x) (fiberMap B S g f)).card := by
  classical
  let maps := labelPerm B S M sizes gap g f
  have preserves (p : Pos t) : p ∈ neighborSlice B S x f ↔
      maps p ∈ neighborSlice B S (g.val x) (fiberMap B S g f) := by
    rw [neighborSlice_mem, neighborSlice_mem]
    change (graph B S).Adj x (point f p) ↔
      (graph B S).Adj (g.val x) (point (fiberMap B S g f) (labelMap B S g f p))
    rw [← image_point B S M sizes gap]
    exact (g.property x (point f p)).symm
  let e := maps.subtypeEquiv preserves
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem neighbor_card_color (u v : U) (side : Bool) (p : Pos t) (color : Fin c)
    (edge : B.color u v = some color) :
    (neighborSlice B S (point (u,side) p) (v,side)).card = (S color).card := by
  classical
  have outside : (v,side) ≠ opposite (point (u,side) p) := by
    intro eq
    have bad : side = (!side) := congrArg (fun f : Fiber U => f.2) eq
    cases side <;> simp at bad
  let translation : Equiv.Perm (Pos t) := Equiv.addLeft p
  have hits (w : Pos t) : w ∈ neighborSlice B S (point (u,side) p) (v,side) ↔ translation w ∈ S color := by
    rw [neighborSlice_mem, graph_point_adj, or_iff_right outside]
    change (side = side ∧ ∃ i, B.color u v = some i ∧ p + w ∈ S i) ↔ p + w ∈ S color
    rw [edge]
    simp
  let e := translation.subtypeEquiv hits
  simpa only [Fintype.card_coe] using Fintype.card_congr e

include sizes gap in
theorem projected_adjacent (zero : ∀ i, 0 ∈ S i) (g : GraphAut (graph B S))
    {u v : U} {i : Fin c} (edge : B.color u v = some i) :
    sideFlag B S g u = sideFlag B S g v ∧
      ∃ j, B.color (baseMap B S g u) (baseMap B S g v) = some j := by
  let a := point (u,false) (0 : Pos t)
  let b := point (v,false) (0 : Pos t)
  have u_ne_v : u ≠ v := by
    rintro rfl
    rw [B.diagonal] at edge
    contradiction
  have adj : (graph B S).Adj a b := Or.inr ⟨rfl,i,edge,by simpa [a,b,point] using zero i⟩
  have mapped := (g.property a b).mpr adj
  rw [image_point B S M sizes gap, image_point B S M sizes gap] at mapped
  rw [fiberMap_decompose B S M sizes gap g u false,
    fiberMap_decompose B S M sizes gap g v false] at mapped
  have different : baseMap B S g u ≠ baseMap B S g v :=
    fun eq => u_ne_v ((basePerm B S M sizes gap g).injective eq)
  rcases mapped with inside | outside
  · have same := congrArg (fun f : Fiber U => f.1) inside
    change baseMap B S g v = baseMap B S g u at same
    exact (different same.symm).elim
  · obtain ⟨same,j,col,_⟩ := outside
    change (false ^^ sideFlag B S g u) = (false ^^ sideFlag B S g v) at same
    exact ⟨by simpa using same, j, col⟩

include sizes gap in
theorem projected_color_forward (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (g : GraphAut (graph B S)) {u v : U} {i : Fin c} (edge : B.color u v = some i) :
    B.color (baseMap B S g u) (baseMap B S g v) = some i := by
  obtain ⟨same,j,col⟩ := projected_adjacent B S M sizes gap zero g edge
  have preserves := neighbor_card_preserved B S M sizes gap g (point (u,false) (0 : Pos t)) (v,false)
  rw [image_point B S M sizes gap, fiberMap_decompose B S M sizes gap,
    fiberMap_decompose B S M sizes gap, same] at preserves
  have before := neighbor_card_color B S u v false (0 : Pos t) i edge
  have after := neighbor_card_color B S (baseMap B S g u) (baseMap B S g v)
    (false ^^ sideFlag B S g v) (labelMap B S g (u,false) 0) j col
  have cards : (S i).card = (S j).card := before.symm.trans (preserves.trans after)
  rwa [distinct cards]

include sizes gap in
theorem projected_color (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (g : GraphAut (graph B S)) (u v : U) :
    B.color (baseMap B S g u) (baseMap B S g v) = B.color u v := by
  cases old : B.color u v with
  | some i =>
    exact projected_color_forward B S M sizes gap zero distinct g old
  | none =>
    cases new : B.color (baseMap B S g u) (baseMap B S g v) with
    | none => rfl
    | some i =>
      have source := projected_color_forward B S M sizes gap zero distinct g⁻¹ new
      rw [baseMap_inv B S M sizes gap, baseMap_inv B S M sizes gap, old] at source
      cases source

end RSGPaper.ColorRemovalProjection

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAutomorphisms

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalFibers
open ColorRemovalProjection
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

theorem values_along_edges {V : Type} (G : SimpleGraph V) (connected : G.Connected)
    {A : Type} (f : V → A) (preserves : ∀ u v, G.Adj u v → f u = f v) :
    ∀ u v : V, f u = f v := by
  have walk {u v : V} (p : G.Walk u v) : f u = f v := by
    induction p with
    | nil => rfl
    | cons edge tail ih => exact (preserves _ _ edge).trans ih
  intro u v
  obtain ⟨w⟩ := connected.preconnected u v
  exact walk w

theorem adj_same_side {u v : U} {color : Fin c} (edge : B.color u v = some color)
    (side : Bool) (x y : Pos t) :
    (graph B S).Adj (point (u,side) x) (point (v,side) y) ↔ x + y ∈ S color := by
  have no : (v,side) ≠ opposite (point (u,side) x) := by
    intro eq
    have bad : side = (!side) := congrArg (fun f : Fiber U => f.2) eq
    cases side <;> simp at bad
  rw [graph_point_adj, or_iff_right no]
  change (side = side ∧ ∃ i, B.color u v = some i ∧ x + y ∈ S i) ↔ _
  simp [edge]

include sizes gap in
theorem side_uniform (zero : ∀ i, 0 ∈ S i) (connected : (baseGraph B).Connected)
    (g : GraphAut (graph B S)) : ∀ u v, sideFlag B S g u = sideFlag B S g v := by
  apply values_along_edges (baseGraph B) connected
  rintro u v ⟨i,edge⟩
  exact (projected_adjacent B S M sizes gap zero g edge).1

include sizes gap in
theorem labels_translate_along (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (g : GraphAut (graph B S)) {u v : U} {i : Fin c} (edge : B.color u v = some i)
    (side : Bool) : ∃ a : Pos t,
      (∀ x, labelMap B S g (u,side) x = x+a) ∧
      ∀ y, labelMap B S g (v,side) y = y+a := by
  have flags := (projected_adjacent B S M sizes gap zero g edge).1
  have color := projected_color_forward B S M sizes gap zero distinct g edge
  have relation : Preserves (S i) (labelPerm B S M sizes gap g (u,side)) (labelPerm B S M sizes gap g (v,side)) := by
    intro x y
    have h := g.property (point (u,side) x) (point (v,side) y)
    rw [image_point B S M sizes gap g (u,side) x, image_point B S M sizes gap g (v,side) y,
      fiberMap_decompose B S M sizes gap g u side, fiberMap_decompose B S M sizes gap g v side, flags] at h
    rw [adj_same_side B S color, adj_same_side B S edge] at h
    exact h
  exact common_translation relation (isolated i) (period i)

include sizes gap in
theorem labels_uniform (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (g : GraphAut (graph B S)) (root : U) (side : Bool) :
    ∀ u x, labelMap B S g (u,side) x = x + labelMap B S g (root,side) 0 := by
  have along {u v : U} (adjacent : (baseGraph B).Adj u v) :=
    Exists.elim adjacent (fun i edge => labels_translate_along B S M sizes gap zero distinct isolated period g edge side)
  have all : ∀ u v, labelMap B S g (u,side) 0 = labelMap B S g (v,side) 0 := by
    apply values_along_edges (baseGraph B) connected
    intro u v edge
    obtain ⟨a,first,second⟩ := along edge
    rw [first 0, second 0]
  intro u x
  obtain ⟨v,edge⟩ := neighbors u
  obtain ⟨a,ux,vx⟩ := along edge
  have zero_atU : labelMap B S g (u,side) 0 = a := by rw [ux 0,zero_add]
  rw [← all u root, zero_atU]
  exact ux x

include sizes gap in
theorem restrict (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (g : GraphAut (graph B S)) (root : U) :
    ∃ (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t),
      (∀ u v, B.color (π u) (π v) = B.color u v) ∧
      ∀ (u : U) (side : Bool) (x : Pos t), g.val (u,side,x) = (π u,side ^^ flipSide,x+shift side) := by
  refine ⟨basePerm B S M sizes gap g, sideFlag B S g root,
    fun side => labelMap B S g (root,side) 0, projected_color B S M sizes gap zero distinct g, ?_⟩
  intro u side x
  change g.val (point (u,side) x) = _
  rw [image_point B S M sizes gap, fiberMap_decompose B S M sizes gap g u side,
    side_uniform B S M sizes gap zero connected g u root,
    labels_uniform B S M sizes gap zero distinct isolated period connected neighbors g root side]
  rfl

end RSGPaper.ColorRemovalAutomorphisms

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAction

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

private theorem xor_side_eq (a b t : Bool) : ((a ^^ t) = (b ^^ t)) ↔ a = b := by
  cases a <;> cases b <;> cases t <;> decide

private theorem xor_opp_eq (a b t : Bool) : ((b ^^ t) = (!(a ^^ t))) ↔ b = (!a) := by
  cases a <;> cases b <;> cases t <;> decide

theorem action_automorphism (B : Palette U c) (S : Fin c → Finset (Pos t))
    (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t) (hπ : π ∈ colored B) :
    action π flipSide shift ∈ GraphAut (graph B S) := by
  rintro ⟨u,a,x⟩ ⟨v,b,y⟩
  change ((π v, b ^^ flipSide) = (π u, !(a ^^ flipSide)) ∨
    ((a ^^ flipSide) = (b ^^ flipSide) ∧
      ∃ i, B.color (π u) (π v) = some i ∧ (x+shift a) + (y+shift b) ∈ S i)) ↔
    ((v,b) = (u,!a) ∨ (a = b ∧ ∃ i, B.color u v = some i ∧ x+y ∈ S i))
  apply or_congr
  · rw [Prod.mk.injEq, Prod.mk.injEq, π.injective.eq_iff, xor_opp_eq]
  · rw [xor_side_eq, hπ u v]
    by_cases same : a = b
    · subst b
      have unchanged : (x+shift a) + (y+shift a) = x+y := by
        calc
          _ = x+y+(shift a+shift a) := by abel
          _ = _ := by rw [add_self,add_zero]
      rw [unchanged]
    · simp [same]

end RSGPaper.ColorRemovalAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.ColorRemovalGroup

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

namespace SideAction

variable {t : ℕ}

@[simp] theorem one_on : (1 : SideAction t).on (1 : Equiv.Perm U) = 1 :=
  read_identity

theorem mul_on (a b : SideAction t) (π σ : Equiv.Perm U) :
    (a*b).on (π*σ) = a.on π * b.on σ := read_compose a b π σ

@[ext] theorem extensionality {a b : SideAction t} (side : a.swap = b.swap)
    (labels : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases side
  cases labels
  rfl

@[simp] theorem one_swap : (1 : SideAction t).swap = false := rfl
@[simp] theorem one_offset (s : Bool) : (1 : SideAction t).offset s = 0 := rfl
theorem mul_swap (a b : SideAction t) : (a*b).swap = (b.swap ^^ a.swap) := rfl
theorem mul_offset (a b : SideAction t) (s : Bool) :
    (a*b).offset s = b.offset s + a.offset (s ^^ b.swap) := rfl

def diagonal (p : Pos t) : SideAction t := ⟨false,fun _ => p⟩

theorem diagonal_commutes (p : Pos t) (a : SideAction t) : diagonal p * a = a * diagonal p := by
  change compose (diagonal p) a = compose a (diagonal p)
  rcases a with ⟨swap,offset⟩
  simp [compose, diagonal, add_comm]

end SideAction

def productAction (B : Palette U c) (S : Fin c → Finset (Pos t)) :
    colored B × SideAction t →* GraphAut (graph B S) where
  toFun q := ⟨q.2.on q.1.val, action_automorphism B S _ _ _ q.1.property⟩
  map_one' := Subtype.ext SideAction.one_on
  map_mul' a b := Subtype.ext (SideAction.mul_on a.2 b.2 a.1.val b.1.val)

theorem product_injective [Nonempty U] (B : Palette U c) (S : Fin c → Finset (Pos t)) :
    Function.Injective (productAction B S) := by
  rintro ⟨π,⟨a,f⟩⟩ ⟨σ,⟨b,g⟩⟩ eq
  have perm : action π.val a f = action σ.val b g := congrArg Subtype.val eq
  obtain ⟨proj,rfl,rfl⟩ := action_parameters perm
  exact Prod.ext (Subtype.ext proj) rfl

section Full

open ColorRemovalRigidity

variable [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
variable (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
variable (isolated : ∀ i, IsolatedDirections (S i))
variable (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
variable (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)

include sizes gap zero distinct isolated period connected neighbors in
theorem product_surjective : Function.Surjective (productAction B S) := by
  intro g
  obtain ⟨root⟩ := connected.nonempty
  obtain ⟨π,b,f,hπ,agrees⟩ := restrict B S M sizes gap zero distinct isolated period connected neighbors g root
  refine ⟨(⟨π,hπ⟩,⟨b,f⟩),?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  exact (agrees u s x).symm

noncomputable def productEquiv : colored B × SideAction t ≃* GraphAut (graph B S) := by
  letI : Nonempty U := connected.nonempty
  exact MulEquiv.ofBijective (productAction B S) ⟨product_injective B S,
    product_surjective B S M sizes gap zero distinct isolated period connected neighbors⟩

end Full

end RSGPaper.ColorRemovalGroup

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.ColorRemovalGroup.SideAction

open RSGRecognition
open ColorRemovalRigidity
open scoped commutatorElement

variable {t : ℕ}

def preserving (s : Bool) (p : Pos t) : SideAction t :=
  ⟨false,fun r => if r = s then 0 else p⟩

def crossing (p : Pos t) : SideAction t := ⟨true,fun _ => p⟩

theorem preserving_fix (s : Bool) (p : Pos t) : (preserving s p).offset s = 0 := by
  simp [preserving]

theorem preserving_other (s : Bool) (p : Pos t) : (preserving s p).offset (!s) = p := by
  cases s <;> simp [preserving]

theorem translation_commutes (a b : SideAction t) (ha : a.swap = false) (hb : b.swap = false) :
    a*b = b*a := by
  apply extensionality
  · simp [mul_swap,ha,hb]
  · funext s
    simp [mul_offset,ha,hb,add_comm]

theorem translation_square (a : SideAction t) (h : a.swap = false) : a*a = 1 := by
  apply extensionality
  · simp [mul_swap,h]
  · funext s
    simp [mul_offset,h,add_self]

theorem crossing_square (p : Pos t) : crossing p * crossing p = 1 := by
  apply extensionality
  · simp [mul_swap,crossing]
  · funext s
    simp [mul_offset,crossing,add_self]

theorem fixed_side (a : SideAction t) {s : Bool} (h : (s ^^ a.swap) = s) : a.swap = false := by
  cases s <;> cases e : a.swap <;> simp_all

theorem crossing_side (a : SideAction t) {s : Bool} (h : (s ^^ a.swap) = (!s)) : a.swap = true := by
  cases s <;> cases e : a.swap <;> simp_all

theorem between_sides (a : SideAction t) (s : Bool) (x y : Pos t)
    (legal : ((s ^^ a.swap) = s ∧ x + a.offset s = x ∧
      ((!s) ^^ a.swap) = (!s) ∧ y + a.offset (!s) = y) ∨
      ((s ^^ a.swap) = (!s) ∧ x + a.offset s = y ∧
        ((!s) ^^ a.swap) = s ∧ y + a.offset (!s) = x)) :
    a = 1 ∨ a = crossing (x+y) := by
  rcases legal with ⟨side,first,_,second⟩ | ⟨side,first,_,second⟩
  · left
    apply extensionality (fixed_side a side)
    funext r
    have atS : a.offset s = 0 := add_left_cancel (first.trans (add_zero x).symm)
    have atOther : a.offset (!s) = 0 := add_left_cancel (second.trans (add_zero y).symm)
    cases s <;> cases r <;> first | exact atS | exact atOther
  · right
    apply extensionality (crossing_side a side)
    funext r
    have atS : a.offset s = x+y := by
      apply add_left_cancel (a := x)
      rw [first,← add_assoc,add_self,zero_add]
    have atOther : a.offset (!s) = x+y := by
      apply add_left_cancel (a := y)
      rw [second,add_comm x y,← add_assoc,add_self,zero_add]
    cases s <;> cases r <;> first | exact atS | exact atOther

end RSGPaper.ColorRemovalGroup.SideAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalProperties

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))

theorem internal (u : U) (s : Bool) (x y : Pos t) :
    (graph B S).Adj (u,s,x) (u,!s,y) := Or.inl rfl

private theorem reachable_same (u : U) (s r : Bool) (x y : Pos t) :
    (graph B S).Reachable (u,s,x) (u,r,y) := by
  cases s <;> cases r
  · exact (internal B S u false x 0).reachable.trans (internal B S u true 0 y).reachable
  · exact (internal B S u false x y).reachable
  · exact (internal B S u true x y).reachable
  · exact (internal B S u true x 0).reachable.trans (internal B S u false 0 y).reachable

theorem connected (zero : ∀ i, 0 ∈ S i) (base : (baseGraph B).Connected) :
    (graph B S).Connected := by
  let lift (u : U) : Vertex U t := (u,false,0)
  have lifts {u v : U} (edge : (baseGraph B).Adj u v) : (graph B S).Adj (lift u) (lift v) := by
    obtain ⟨i,col⟩ := edge
    exact Or.inr ⟨rfl,i,col,by change (0 : Pos t) + 0 ∈ S i; simpa only [zero_add] using zero i⟩
  have reachable (u v : U) : (graph B S).Reachable (lift u) (lift v) := by
    have path := base.preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (lifts edge).reachable
  obtain ⟨root⟩ := base.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨lift root,?_⟩
  rintro ⟨v,r,y⟩
  exact (reachable root v).trans (reachable_same B S v false r 0 y)

def shade (f : U → Bool) (x : Vertex U t) : Bool := f x.1 ^^ x.2.1

theorem shade_ne (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v)
    {x y : Vertex U t} (adjacent : (graph B S).Adj x y) : shade f x ≠ shade f y := by
  rcases x with ⟨u,s,p⟩
  rcases y with ⟨v,r,q⟩
  rcases adjacent with pair | ⟨same,i,color,_⟩
  · change (v,r) = (u,!s) at pair
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    cases s <;> cases h : f v <;> simp [shade,h]
  · change s = r at same
    subst r
    have colors := proper u v ⟨i,color⟩
    change (f u ^^ s) ≠ (f v ^^ s)
    cases s <;> simpa using colors

theorem bipartite (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v) :
    (graph B S).IsBipartite := by
  let color : Bool ≃ Fin 2 := finTwoEquiv.symm
  refine ⟨SimpleGraph.Coloring.mk (fun x => color (shade f x)) ?_⟩
  intro x y h
  exact color.injective.ne (shade_ne B S f proper h)

section Finite

variable [Fintype U]

theorem same_neighbors (M : ℕ) (sizes : ∀ i, (S i).card ≤ M)
    (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (period : ∀ i a, (∀ p, p+a ∈ S i ↔ p ∈ S i) → a = 0)
    (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (x y : Vertex U t) (same : ∀ z, (graph B S).Adj x z ↔ (graph B S).Adj y z) :
    x = y := by
  have common_eq : common B S x y = common B S x x := by
    ext z
    simp only [common_mem, ← same z]
  have sameFiber : fiber x = fiber y := (intrinsic B S M sizes gap x y).mpr
    (common_eq.symm ▸ same_lower B S x x rfl)
  rcases x with ⟨u,s,p⟩
  rcases y with ⟨v,r,q⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj sameFiber
  obtain ⟨w,i,edge⟩ := neighbors u
  have translation := period i (p+q) (fun a => by
    have atPoint := same (point (w,s) (p+a))
    change (graph B S).Adj (point (u,s) p) (point (w,s) (p+a)) ↔
      (graph B S).Adj (point (u,s) q) (point (w,s) (p+a)) at atPoint
    rw [adj_same_side B S edge, adj_same_side B S edge] at atPoint
    have first : p+(p+a) = a := by rw [← add_assoc, add_self, zero_add]
    have second : q+(p+a) = a+(p+q) := by abel
    rw [first,second] at atPoint
    exact atPoint.symm)
  have eq : p = q := by
    calc
      p = (p+q)+q := by rw [add_assoc, add_self, add_zero]
      _ = q := by rw [translation,zero_add]
  rw [eq]

theorem no_module (zero : ∀ i, 0 ∈ S i) (base : (baseGraph B).Connected)
    (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v)
    (M : ℕ) (sizes : ∀ i, (S i).card ≤ M)
    (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (period : ∀ i a, (∀ p, p+a ∈ S i ↔ p ∈ S i) → a = 0)
    (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v) :
    NoNontrivialModule (graph B S) := by
  intro C module
  by_cases occupied : C.Nonempty
  · obtain ⟨u,uC⟩ := occupied
    by_cases mixed : ∃ v ∈ C, shade f v ≠ shade f u
    · obtain ⟨v,vC,other⟩ := mixed
      have stays {x y : Vertex U t} (edge : (graph B S).Adj x y) (inside : x ∈ C) : y ∈ C := by
        by_contra outside
        rcases module y outside with all | none
        · have xside := shade_ne B S f proper (all u uC)
          have yside := shade_ne B S f proper (all v vC)
          exact other (by cases hu : shade f u <;> cases hv : shade f v <;>
            cases hy : shade f y <;> simp_all)
        · exact none x inside ((graph B S).adj_symm edge)
      right
      apply Set.eq_univ_of_forall
      intro z
      have path := (connected B S zero base).preconnected u z
      rw [SimpleGraph.reachable_eq_reflTransGen] at path
      induction path with
      | refl => exact uC
      | tail _ edge ih => exact stays edge ih
    · left
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x xC y yC
      apply same_neighbors B S M sizes gap period neighbors
      intro z
      by_cases inside : z ∈ C
      · have sides (w : Vertex U t) (wC : w ∈ C) : shade f w = shade f u := by
          by_contra ne
          exact mixed ⟨w,wC,ne⟩
        have noX : ¬ (graph B S).Adj x z := fun edge =>
          shade_ne B S f proper edge ((sides x xC).trans (sides z inside).symm)
        have noY : ¬ (graph B S).Adj y z := fun edge =>
          shade_ne B S f proper edge ((sides y yC).trans (sides z inside).symm)
        simp [noX,noY]
      · rcases module z inside with all | none
        · simp [(graph B S).adj_symm (all x xC), (graph B S).adj_symm (all y yC)]
        · have noX : ¬ (graph B S).Adj x z := fun edge => none x xC ((graph B S).adj_symm edge)
          have noY : ¬ (graph B S).Adj y z := fun edge => none y yC ((graph B S).adj_symm edge)
          simp [noX,noY]
  · left
    simp [Set.not_nonempty_iff_eq_empty.mp occupied]

end Finite

end RSGPaper.ColorRemovalProperties

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem colored_base : colored B ≤ GraphAut (baseGraph B) := by
  intro g preserves u v
  change (∃ i, B.color (g u) (g v) = some i) ↔ ∃ i, B.color u v = some i
  rw [preserves u v]

def lift : H × SideAction t →* GraphAut (graph B S) where
  toFun a := productAction B S (⟨a.1.val,coloredH a.1.property⟩,a.2)
  map_one' := (productAction B S).map_one
  map_mul' a b := (productAction B S).map_mul
    (⟨a.1.val,coloredH a.1.property⟩,a.2) (⟨b.1.val,coloredH b.1.property⟩,b.2)

theorem lift_reads (h : H) (a : SideAction t) (u : U) (s : Bool) (x : Pos t) :
    (lift B S H coloredH (h,a)).val (u,s,x) = (h.val u,s ^^ a.swap,x+a.offset s) := rfl

def support : Subgroup (Equiv.Perm (Vertex U t)) :=
  ((GraphAut (graph B S)).subtype.comp (lift B S H coloredH)).range

theorem lift_mem (z : H × SideAction t) : (lift B S H coloredH z).val ∈ support B S H coloredH :=
  ⟨z,rfl⟩

theorem support_graph : support B S H coloredH ≤ GraphAut (graph B S) := by
  rintro _ ⟨z,rfl⟩
  exact (lift B S H coloredH z).property

theorem lift_square (h : H) (a : SideAction t) (base : h*h = 1) (side : a*a = 1) :
    lift B S H coloredH (h,a) * lift B S H coloredH (h,a) = 1 := by
  rw [← map_mul, show (h,a)*(h,a) = 1 from Prod.ext base side, map_one]

theorem lift_commutes (h k : H) (a b : SideAction t) (base : h*k = k*h) (side : a*b = b*a) :
    lift B S H coloredH (h,a) * lift B S H coloredH (k,b) =
      lift B S H coloredH (k,b) * lift B S H coloredH (h,a) := by
  rw [← map_mul, ← map_mul]
  exact congrArg (lift B S H coloredH) (Prod.ext base side)

theorem vertex_witness (u : U) (s : Bool) (x offset : Pos t) (nonzero : offset ≠ 0)
    (h : H) (square : h*h = 1) (fix : h.val u = u)
    (moves : ∀ v, (baseGraph B).Adj u v → h.val v ≠ v)
    (central : ∀ k : H, k.val u = u → h*k = k*h) :
    ∃ f : GraphAut (graph B S), f.val ∈ support B S H coloredH ∧
      ValidAt (graph B S) (.inl (u,s,x)) f ∧
      ∀ g : GraphAut (graph B S), g.val ∈ support B S H coloredH →
        g.val (u,s,x) = (u,s,x) → f*g = g*f := by
  let a := SideAction.preserving s offset
  let f := lift B S H coloredH (h,a)
  have offset_other : a.offset (!s) = offset := SideAction.preserving_other s offset
  have swap : a.swap = false := rfl
  have fixOffset : a.offset s = 0 := SideAction.preserving_fix s offset
  refine ⟨f,lift_mem B S H coloredH (h,a),?_,?_⟩
  · refine ⟨lift_square B S H coloredH h a square (SideAction.translation_square a swap), ?_, ?_, ?_⟩
    · intro identity
      have hEq := congrArg (fun g : GraphAut (graph B S) => (g.val (u,!s,x)).2.2) identity
      change x + a.offset (!s) = x at hEq
      rw [offset_other] at hEq
      exact nonzero (add_left_cancel (hEq.trans (add_zero x).symm))
    · change (h.val u,s ^^ a.swap,x + a.offset s) = (u,s,x)
      rw [fix,swap,fixOffset,Bool.xor_false,add_zero]
    · rintro ⟨v,r,y⟩ adjacent fixed
      change (h.val v,r ^^ a.swap,y+a.offset r) = (v,r,y) at fixed
      rcases adjacent with internal | ⟨_,i,edge,_⟩
      · have side : r = !s := congrArg (fun p : Fiber U => p.2) internal
        have value : y+a.offset r = y := congrArg (fun p : Vertex U t => p.2.2) fixed
        rw [side,offset_other] at value
        exact nonzero (add_left_cancel (value.trans (add_zero y).symm))
      · have base : h.val v = v := congrArg (fun p : Vertex U t => p.1) fixed
        exact moves v ⟨i,edge⟩ base
  · intro g member fixed
    obtain ⟨⟨k,b⟩,eq⟩ := member
    have repr : lift B S H coloredH (k,b) = g := Subtype.ext eq
    subst g
    change (k.val u,s ^^ b.swap,x+b.offset s) = (u,s,x) at fixed
    have base : k.val u = u := congrArg (fun p : Vertex U t => p.1) fixed
    have side : (s ^^ b.swap) = s := congrArg (fun p : Vertex U t => p.2.1) fixed
    exact lift_commutes B S H coloredH h k a b (central k base)
      (SideAction.translation_commutes a b swap (SideAction.fixed_side b side))

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {V : Type}

theorem valid_swap (G : SimpleGraph V) {u v : V} (adj : G.Adj u v)
    (f : GraphAut G) (square : f*f = 1) (forward : f.val u = v) (backward : f.val v = u) :
    ValidAt G (.inr ⟨s(u,v),adj⟩) f := by
  refine ⟨square, ?_, ?_⟩
  · intro identity
    have same := congrArg (fun h : GraphAut G => h.val u) identity
    exact (G.ne_of_adj adj) (same.symm.trans forward)
  · intro a b pair
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨forward,backward⟩
    · exact ⟨backward,forward⟩

theorem setwise (G : SimpleGraph V) {u v : V} (adj : G.Adj u v) (g : GraphAut G)
    (h : edgeImage G g ⟨s(u,v),adj⟩ = ⟨s(u,v),adj⟩) :
    (g.val u = u ∧ g.val v = v) ∨ (g.val u = v ∧ g.val v = u) :=
  Sym2.eq_iff.mp (congrArg Subtype.val h)

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem add_pair (x y : Pos t) : x+(x+y) = y := by rw [← add_assoc,add_self,zero_add]

theorem internal_witness (u : U) (s : Bool) (x y : Pos t) :
    let G := graph B S
    let e : G.edgeSet := ⟨s((u,s,x),(u,!s,y)),ColorRemovalProperties.internal B S u s x y⟩
    ∃ f : GraphAut G, f.val ∈ support B S H coloredH ∧ ValidAt G (.inr e) f ∧
      ∀ g : GraphAut G, g.val ∈ support B S H coloredH → edgeImage G g e = e → f*g = g*f := by
  let a := SideAction.crossing (x+y)
  let f := lift B S H coloredH (1,a)
  let e : (graph B S).edgeSet := ⟨s((u,s,x),(u,!s,y)),ColorRemovalProperties.internal B S u s x y⟩
  refine ⟨f,lift_mem B S H coloredH (1,a),?_,?_⟩
  · apply valid_swap _ _ f (lift_square B S H coloredH 1 a (one_mul _) (SideAction.crossing_square _))
    · change (u,s ^^ true,x+(x+y)) = (u,!s,y)
      rw [Bool.xor_true,add_pair]
    · change (u,!s ^^ true,y+(x+y)) = (u,s,x)
      rw [Bool.xor_true,Bool.not_not,add_comm x y,add_pair]
  · intro g belong fixes
    obtain ⟨⟨k,b⟩,eq⟩ := belong
    have repr : lift B S H coloredH (k,b) = g := Subtype.ext eq
    subst g
    have reaches := setwise _ (ColorRemovalProperties.internal B S u s x y) _ fixes
    simp only [lift_reads] at reaches
    have orient := SideAction.between_sides b s x y (by
      rcases reaches with ⟨first,second⟩ | ⟨first,second⟩
      · left
        exact ⟨congrArg (fun p : Vertex U t => p.2.1) first,
          congrArg (fun p : Vertex U t => p.2.2) first,
          congrArg (fun p : Vertex U t => p.2.1) second,
          congrArg (fun p : Vertex U t => p.2.2) second⟩
      · right
        exact ⟨congrArg (fun p : Vertex U t => p.2.1) first,
          congrArg (fun p : Vertex U t => p.2.2) first,
          congrArg (fun p : Vertex U t => p.2.1) second,
          congrArg (fun p : Vertex U t => p.2.2) second⟩)
    have side : a*b = b*a := by
      rcases orient with rfl | rfl
      · rw [mul_one,one_mul]
      · rfl
    exact lift_commutes B S H coloredH 1 k a b (by rw [one_mul,mul_one]) side

theorem external_witness {u v : U} {i : Fin c} (edge : B.color u v = some i)
    (s : Bool) (x y : Pos t) (label : x+y ∈ S i)
    (h : H) (square : h*h = 1) (forward : h.val u = v) (backward : h.val v = u)
    (central : ∀ k : H, ((k.val u = u ∧ k.val v = v) ∨ (k.val u = v ∧ k.val v = u)) → h*k = k*h) :
    let G := graph B S
    let adjacent : G.Adj (u,s,x) (v,s,y) := Or.inr ⟨rfl,i,edge,label⟩
    let e : G.edgeSet := ⟨s((u,s,x),(v,s,y)),adjacent⟩
    ∃ f : GraphAut G, f.val ∈ support B S H coloredH ∧ ValidAt G (.inr e) f ∧
      ∀ g : GraphAut G, g.val ∈ support B S H coloredH → edgeImage G g e = e → f*g = g*f := by
  let a := SideAction.diagonal (x+y)
  let f := lift B S H coloredH (h,a)
  have adjacent : (graph B S).Adj (u,s,x) (v,s,y) := Or.inr ⟨rfl,i,edge,label⟩
  refine ⟨f,lift_mem B S H coloredH (h,a),?_,?_⟩
  · apply valid_swap _ adjacent f (lift_square B S H coloredH h a square (SideAction.translation_square a rfl))
    · change (h.val u,s ^^ false,x+(x+y)) = (v,s,y)
      rw [forward,Bool.xor_false,add_pair]
    · change (h.val v,s ^^ false,y+(x+y)) = (u,s,x)
      rw [backward,Bool.xor_false,add_comm x y,add_pair]
  · intro g belong fixes
    obtain ⟨⟨k,b⟩,eq⟩ := belong
    have repr : lift B S H coloredH (k,b) = g := Subtype.ext eq
    subst g
    have reaches := setwise _ adjacent _ fixes
    simp only [lift_reads] at reaches
    have stabilizes : (k.val u = u ∧ k.val v = v) ∨ (k.val u = v ∧ k.val v = u) := reaches.imp
      (fun h => ⟨congrArg (fun p : Vertex U t => p.1) h.1,congrArg (fun p : Vertex U t => p.1) h.2⟩)
      (fun h => ⟨congrArg (fun p : Vertex U t => p.1) h.1,congrArg (fun p : Vertex U t => p.1) h.2⟩)
    exact lift_commutes B S H coloredH h k a b (central k stabilizes) (SideAction.diagonal_commutes _ _)

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ColorRemovalBackward

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (zero : ∀ i, 0 ∈ S i)

def layer (u : U) : Vertex U t := (u,false,0)

include zero in
theorem layer_adj {u v : U} (edge : (baseGraph B).Adj u v) :
    (graph B S).Adj (layer u) (layer v) := by
  obtain ⟨i,col⟩ := edge
  exact Or.inr ⟨rfl,i,col,by change (0 : Pos t)+0 ∈ S i; rw [zero_add]; exact zero i⟩

def layerEdge (e : (baseGraph B).edgeSet) : (graph B S).edgeSet where
  val := e.val.map layer
  property := by
    obtain ⟨⟨u,v⟩,adj⟩ := e
    exact layer_adj B S zero adj

def layerIndex (a : Index (baseGraph B)) : Index (graph B S) :=
  Sum.map layer (layerEdge B S zero) a

def layerAt : (k : IndexKind) → IdxType (baseGraph B) k → IdxType (graph B S) k
  | .vertex => layer
  | .edge => layerEdge B S zero
  | .full => layerIndex B S zero

theorem layer_to_index (k : IndexKind) (a : IdxType (baseGraph B) k) :
    toIndex (graph B S) k (layerAt B S zero k a) = layerIndex B S zero (toIndex (baseGraph B) k a) := by
  cases k <;> rfl

section Projection

variable (E : colored B × SideAction t ≃* GraphAut (graph B S))
variable (reads : ∀ a, E a = productAction B S a)

def projectColor : GraphAut (graph B S) →* colored B :=
  (MonoidHom.fst (colored B) (SideAction t)).comp E.symm.toMonoidHom

def project : GraphAut (graph B S) →* GraphAut (baseGraph B) :=
  (Subgroup.inclusion (colored_base B)).comp (projectColor B S E)

theorem project_colored (g : GraphAut (graph B S)) : (project B S E g).val ∈ colored B :=
  (projectColor B S E g).property

include reads in
theorem projection_read (g : GraphAut (graph B S)) (u : U) (s : Bool) (x : Pos t) :
    g.val (u,s,x) = ((project B S E g).val u,s ^^ (E.symm g).2.swap,x+(E.symm g).2.offset s) := by
  have repr : g = productAction B S (E.symm g) := (E.apply_symm_apply g).symm.trans (reads _)
  exact congrArg (fun g' : GraphAut (graph B S) => g'.val (u,s,x)) repr

def PreservesLayer (g : GraphAut (graph B S)) : Prop :=
  ∀ u, g.val (layer u) = layer ((project B S E g).val u)

include reads in
theorem layer_from_one (g : GraphAut (graph B S)) {u v : U} (moves : g.val (layer u) = layer v) :
    PreservesLayer B S E g := by
  have form := (projection_read B S E reads g u false (0 : Pos t)).symm.trans moves
  have sw : (E.symm g).2.swap = false := by
    have h := congrArg (fun z : Vertex U t => z.2.1) form
    change (false ^^ (E.symm g).2.swap) = false at h
    simpa only [Bool.false_xor] using h
  have label : (E.symm g).2.offset false = 0 := by
    have h := congrArg (fun z : Vertex U t => z.2.2) form
    change 0 + (E.symm g).2.offset false = 0 at h
    simpa only [zero_add] using h
  intro w
  change g.val (w,false,0) = ((project B S E g).val w,false,0)
  rw [projection_read B S E reads,sw,label,Bool.xor_false,add_zero]

include reads in
theorem layer_from_valid (g : GraphAut (graph B S)) (a : Index (baseGraph B))
    (valid : ValidAt (graph B S) (layerIndex B S zero a) g) : PreservesLayer B S E g := by
  rcases a with u | e
  · exact layer_from_one B S E reads g valid.2.2.1
  · obtain ⟨⟨u,v⟩,adj⟩ := e
    exact layer_from_one B S E reads g (valid.2.2 (layer u) (layer v) rfl).1

theorem edge_natural (g : GraphAut (graph B S)) (stable : PreservesLayer B S E g)
    (e : (baseGraph B).edgeSet) :
    edgeImage (graph B S) g (layerEdge B S zero e) =
      layerEdge B S zero (edgeImage (baseGraph B) (project B S E g) e) := by
  obtain ⟨⟨u,v⟩,adj⟩ := e
  apply Subtype.ext
  change s(g.val (layer u),g.val (layer v)) =
    s(layer ((project B S E g).val u),layer ((project B S E g).val v))
  rw [stable u,stable v]

theorem act_natural (g : GraphAut (graph B S)) (stable : PreservesLayer B S E g) (k : IndexKind)
    (a : IdxType (baseGraph B) k) :
    actK (graph B S) k g (layerAt B S zero k a) =
      layerAt B S zero k (actK (baseGraph B) k (project B S E g) a) := by
  cases k with
  | vertex => exact stable a
  | edge => exact edge_natural B S zero E g stable a
  | full =>
    rcases a with u | e
    · exact congrArg Sum.inl (stable u)
    · exact congrArg Sum.inr (edge_natural B S zero E g stable e)

theorem valid_project (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (g : GraphAut (graph B S)) (stable : PreservesLayer B S E g) (a : Index (baseGraph B))
    (valid : ValidAt (graph B S) (layerIndex B S zero a) g) :
    ValidAt (baseGraph B) a (project B S E g) := by
  let p := project B S E
  have square : p g * p g = 1 := by rw [← map_mul,valid.1,map_one]
  rcases a with u | e
  · have moves (v : U) (adj : (baseGraph B).Adj u v) : (p g).val v ≠ v := by
      intro never
      apply valid.2.2.2 (layer v) (layer_adj B S zero adj)
      exact (stable v).trans (congrArg layer never)
    refine ⟨square,?_,?_,moves⟩
    · intro id
      obtain ⟨v,adj⟩ := neighbors u
      exact moves v adj (congrArg (fun h : GraphAut (baseGraph B) => h.val v) id)
    · exact congrArg (fun x : Vertex U t => x.1) ((stable u).symm.trans valid.2.2.1)
  · obtain ⟨⟨u,v⟩,adj⟩ := e
    obtain ⟨forward,backward⟩ := valid.2.2 (layer u) (layer v) rfl
    exact valid_swap _ adj (p g) square
      (congrArg (fun x : Vertex U t => x.1) ((stable u).symm.trans forward))
      (congrArg (fun x : Vertex U t => x.1) ((stable v).symm.trans backward))

include reads zero in
theorem compatible (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (k : IndexKind) {σ : IdxType (graph B S) k → GraphAut (graph B S)} (works : IsSystem (graph B S) k σ) :
    ∃ τ : IdxType (baseGraph B) k → GraphAut (baseGraph B),
      IsSystem (baseGraph B) k τ ∧ ∀ a, (τ a).val ∈ colored B := by
  let p := project B S E
  let j := layerAt B S zero k
  let τ := p ∘ σ ∘ j
  have valid (a : IdxType (baseGraph B) k) : ValidAt (graph B S)
      (layerIndex B S zero (toIndex (baseGraph B) k a)) (σ (j a)) := by
    have h : ValidAt (graph B S) (toIndex (graph B S) k (layerAt B S zero k a)) (σ (j a)) := works.1 (j a)
    rw [layer_to_index B S zero k a] at h
    exact h
  have stable (a : IdxType (baseGraph B) k) :=
    layer_from_valid B S zero E reads (σ (j a)) _ (valid a)
  refine ⟨τ,⟨fun a => valid_project B S zero E neighbors _ (stable a) _ (valid a),?_⟩,
    fun a => project_colored B S E (σ (j a))⟩
  intro a b
  have h := works.2 (j a) (j b)
  change σ (actK (graph B S) k (σ (j a)) (layerAt B S zero k b)) * σ (j a) = σ (j a) * σ (j b) at h
  have image := act_natural B S zero E (σ (j a)) (stable a) k b
  rw [image] at h
  change p (σ (layerAt B S zero k (actK (baseGraph B) k ((project B S E) (σ (j a))) b))) *
    p (σ (j a)) = p (σ (j a)) * p (σ (j b))
  simpa only [map_mul] using congrArg p h

end Projection

end RSGPaper.ColorRemovalBackward

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ColorRemovalForward

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {V : Type}

def VertexSource (G : SimpleGraph V) (H : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ u, ∃ h : H, h*h = 1 ∧ h.val u = u ∧ (∀ v, G.Adj u v → h.val v ≠ v) ∧
    ∀ k : H, k.val u = u → h*k = k*h

def EdgeSource (G : SimpleGraph V) (H : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ u v, G.Adj u v → ∃ h : H, h*h = 1 ∧ h.val u = v ∧ h.val v = u ∧
    ∀ k : H, ((k.val u = u ∧ k.val v = v) ∨ (k.val u = v ∧ k.val v = u)) → h*k = k*h

theorem act_identity (G : SimpleGraph V) (k : IndexKind) (a : IdxType G k) :
    actK G k 1 a = a := by
  cases k with
  | vertex => rfl
  | edge =>
    obtain ⟨⟨u,v⟩,adj⟩ := a
    exact Subtype.ext rfl
  | full =>
    rcases a with u | e
    · rfl
    · obtain ⟨⟨u,v⟩,adj⟩ := e
      rfl

theorem central_base (G : SimpleGraph V) {k : IndexKind} {H : Subgroup (Equiv.Perm V)}
    (hG : H ≤ GraphAut G) {σ : IdxType G k → GraphAut G} (supports : Supports G k H σ)
    (a : IdxType G k) (g : H) (fixed : actK G k ⟨g.val,hG g.property⟩ a = a) :
    (⟨(σ a).val,supports.1 a⟩ : H)*g = g*(⟨(σ a).val,supports.1 a⟩ : H) := by
  let fg : GraphAut G := ⟨g.val,hG g.property⟩
  have eq := supports.2 fg g.property a
  change actK G k fg a = a at fixed
  rw [fixed] at eq
  apply Subtype.ext
  change (σ a).val * g.val = g.val * (σ a).val
  have comm : σ a * fg = fg * σ a := by
    calc
      _ = (fg * σ a * fg⁻¹) * fg := congrArg (· * fg) eq
      _ = _ := by simp only [mul_assoc,inv_mul_cancel,mul_one]
  exact congrArg (fun f : GraphAut G => f.val) comm

theorem vertex_source (G : SimpleGraph V) {k : IndexKind} {H : Subgroup (Equiv.Perm V)}
    (hG : H ≤ GraphAut G) {σ : IdxType G k → GraphAut G} (system : IsSystem G k σ)
    (supports : Supports G k H σ) (kind : k ≠ .edge) : VertexSource G H := by
  intro u
  have has : ∃ a : IdxType G k, toIndex G k a = .inl u ∧
      ∀ g : GraphAut G, g.val u = u → actK G k g a = a := by
    cases k with
    | vertex => exact ⟨u,rfl,fun _ fixed => fixed⟩
    | edge => exact (kind rfl).elim
    | full => exact ⟨.inl u,rfl,fun _ fixed => congrArg Sum.inl fixed⟩
  obtain ⟨a,ha,map⟩ := has
  have valid := system.1 a
  rw [ha] at valid
  refine ⟨⟨(σ a).val,supports.1 a⟩, Subtype.ext (congrArg (fun f : GraphAut G => f.val) valid.1),
    valid.2.2.1,valid.2.2.2,fun g fixed => ?_⟩
  exact central_base G hG supports a g (map _ fixed)

theorem edge_source (G : SimpleGraph V) {k : IndexKind} {H : Subgroup (Equiv.Perm V)}
    (hG : H ≤ GraphAut G) {σ : IdxType G k → GraphAut G} (system : IsSystem G k σ)
    (supports : Supports G k H σ) (kind : k ≠ .vertex) : EdgeSource G H := by
  intro u v adjacent
  let e : G.edgeSet := ⟨s(u,v),adjacent⟩
  have has : ∃ a : IdxType G k, toIndex G k a = .inr e ∧
      ∀ g : GraphAut G, edgeImage G g e = e → actK G k g a = a := by
    cases k with
    | vertex => exact (kind rfl).elim
    | edge => exact ⟨e,rfl,fun _ fixed => fixed⟩
    | full => exact ⟨.inr e,rfl,fun _ fixed => congrArg Sum.inr fixed⟩
  obtain ⟨a,ha,map⟩ := has
  have valid := system.1 a
  rw [ha] at valid
  obtain ⟨first,last⟩ := valid.2.2 u v rfl
  refine ⟨⟨(σ a).val,supports.1 a⟩,Subtype.ext (congrArg (fun f : GraphAut G => f.val) valid.1),first,last,fun g fixed => ?_⟩
  let fg : GraphAut G := ⟨g.val,hG g.property⟩
  have edgeFixed : edgeImage G fg e = e := Subtype.ext (Sym2.eq_iff.mpr fixed)
  exact central_base G hG supports a g (map fg edgeFixed)

section Lift

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem all_edges (source : EdgeSource (baseGraph B) H) (e : (graph B S).edgeSet) :
    ∃ f : GraphAut (graph B S), f.val ∈ support B S H coloredH ∧ ValidAt (graph B S) (.inr e) f ∧
      ∀ g : GraphAut (graph B S), g.val ∈ support B S H coloredH →
        edgeImage (graph B S) g e = e → f*g = g*f := by
  obtain ⟨⟨⟨u,s,x⟩,⟨v,r,y⟩⟩,adjacent⟩ := e
  change (graph B S).Adj (u,s,x) (v,r,y) at adjacent
  rcases adjacent with internal | ⟨same,i,color,rel⟩
  · change (v,r) = (u,!s) at internal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj internal
    exact internal_witness B S H coloredH v s x y
  · change s = r at same
    subst r
    obtain ⟨h,square,exFirst,exLast,commutes⟩ := source u v ⟨i,color⟩
    exact external_witness B S H coloredH color s x y rel h square exFirst exLast commutes

theorem lift_criterion (k : IndexKind) (offset : Pos t) (hn : offset ≠ 0)
    (vertices : k ≠ .edge → VertexSource (baseGraph B) H)
    (edges : k ≠ .vertex → EdgeSource (baseGraph B) H) :
    CentralWitnessCriterion (graph B S) k (support B S H coloredH) := by
  intro a
  refine ⟨1,(support B S H coloredH).one_mem,?_⟩
  rw [act_identity]
  cases k with
  | vertex =>
    obtain ⟨u,s,x⟩ := a
    obtain ⟨f,sq,fixed,moves,central⟩ := vertices (by decide) u
    exact vertex_witness B S H coloredH u s x offset hn f sq fixed moves central
  | edge =>
    exact all_edges B S H coloredH (edges (by decide)) a
  | full =>
    rcases a with root | edge
    · obtain ⟨u,s,x⟩ := root
      obtain ⟨f,sq,fixed,moves,central⟩ := vertices (by decide) u
      obtain ⟨w,member,valid,center⟩ := vertex_witness B S H coloredH u s x offset hn f sq fixed moves central
      refine ⟨w,member,valid,fun g h fixed => center g h ?_⟩
      exact Sum.inl.inj fixed
    · have result := all_edges B S H coloredH (edges (by decide)) edge
      obtain ⟨f,member,valid,center⟩ := result
      refine ⟨f,member,valid,fun g h fixed => center g h ?_⟩
      exact Sum.inr.inj fixed

theorem compatible [Finite U] (k : IndexKind) (offset : Pos t) (hn : offset ≠ 0)
    (σ : IdxType (baseGraph B) k → GraphAut (baseGraph B)) (system : IsSystem (baseGraph B) k σ)
    (charted : ∀ a, (σ a).val ∈ colored B) : HasSystem (graph B S) k := by
  let H := witnessGroup (baseGraph B) k σ
  have col : H ≤ colored B := (Subgroup.closure_le _).mpr (by rintro _ ⟨a,rfl⟩; exact charted a)
  have base := (thm_3_2_supporting_subgroup_criterion (baseGraph B) k).2.1 σ system
  have center := lift_criterion B S H col k offset hn
    (vertex_source (baseGraph B) (col.trans (colored_base B)) system base)
    (edge_source (baseGraph B) (col.trans (colored_base B)) system base)
  obtain ⟨τ,works,_⟩ :=
    ((thm_3_2_supporting_subgroup_criterion (graph B S) k).1 _ (support_graph B S H col)).mpr center
  exact ⟨τ,works⟩

end Lift

end RSGPaper.ColorRemovalForward

end

section

set_option autoImplicit false

noncomputable section

namespace RSGPaper.ColorRemovalCompatible

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalRigidity
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {U : Type} {c t : ℕ}

theorem transitive (B : Palette U c) (S : Fin c → Finset (Pos t))
    (coloredTransitive : ∀ u v, ∃ π : colored B, π.val u = v) : IsVertexTransitive (graph B S) := by
  rintro ⟨u,s,x⟩ ⟨v,r,y⟩
  obtain ⟨π,maps⟩ := coloredTransitive u v
  let a : SideAction t := ⟨s ^^ r,fun _ => x+y⟩
  refine ⟨productAction B S (π,a),?_⟩
  change (π.val u,s ^^ (s ^^ r),x+(x+y)) = (v,r,y)
  rw [maps,add_pair]
  cases s <;> cases r <;> rfl

theorem has_system_iff [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t))
    (M : ℕ) (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
    (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (offset : Pos t) (nonzero : offset ≠ 0) (k : IndexKind) :
    HasSystem (graph B S) k ↔
      ∃ σ : IdxType (baseGraph B) k → GraphAut (baseGraph B),
        IsSystem (baseGraph B) k σ ∧ ∀ a, (σ a).val ∈ colored B := by
  constructor
  · rintro ⟨σ,works⟩
    let e := productEquiv B S M sizes gap zero distinct isolated period connected neighbors
    exact ColorRemovalBackward.compatible B S zero e (fun _ => rfl) neighbors k works
  · rintro ⟨σ,works,colors⟩
    exact ColorRemovalForward.compatible B S k offset nonzero σ works colors

end RSGPaper.ColorRemovalCompatible

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalPlants

open ColorRemovalRigidity

variable {t : ℕ}

def anchorForbidden (offsets placed excluded : Finset (Pos t)) : Finset (Pos t) :=
  ((offsets.product placed).product excluded).image fun q => q.1.1 + q.1.2 + q.2

theorem anchorForbidden_card (offsets placed excluded : Finset (Pos t)) :
    (anchorForbidden offsets placed excluded).card ≤ offsets.card * placed.card * excluded.card := by
  unfold anchorForbidden
  refine (Finset.card_image_le).trans ?_
  simp

theorem fresh_anchor (offsets placed excluded : Finset (Pos t))
    (room : offsets.card * placed.card * excluded.card < Fintype.card (Pos t)) :
    ∃ a : Pos t, ∀ o ∈ offsets, ∀ p ∈ placed, a + o + p ∉ excluded := by
  have small := (anchorForbidden_card offsets placed excluded).trans_lt room
  have exists_fresh : ∃ a, a ∉ anchorForbidden offsets placed excluded := by
    by_contra! every
    rw [Finset.eq_univ_of_forall every, Finset.card_univ] at small
    exact (Nat.lt_irrefl _) small
  obtain ⟨a, fresh⟩ := exists_fresh
  refine ⟨a, fun o ho p hp h => fresh ?_⟩
  unfold anchorForbidden
  apply Finset.mem_image.mpr
  refine ⟨((o,p), a + o + p), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ho,hp⟩, h⟩, ?_⟩
  have eq : o + p + (a + o + p) = a + (o + o) + (p + p) := by abel
  rw [eq, add_self, add_self, add_zero, add_zero]

def place (a : Pos t) (offsets : Finset (Pos t)) : Finset (Pos t) :=
  offsets.map ⟨(a + ·), fun _ _ h => add_left_cancel h⟩

theorem mem_place (a : Pos t) (offsets : Finset (Pos t)) (p : Pos t) :
    p ∈ place a offsets ↔ ∃ o ∈ offsets, a + o = p := by
  rw [place, Finset.mem_map]
  rfl

theorem placed_disjoint (a : Pos t) (offsets placed : Finset (Pos t))
    (cross : ∀ o ∈ offsets, ∀ p ∈ placed, a + o + p ≠ 0) :
    Disjoint placed (place a offsets) := by
  rw [Finset.disjoint_left]
  intro p hp himage
  obtain ⟨o, ho, eq⟩ := (mem_place a offsets p).mp himage
  exact cross o ho p hp ((congrArg (· + p) eq).trans (add_self p))

theorem same_side (A B : Finset (Pos t)) (d : Pos t)
    (cross : ∀ x ∈ A, ∀ y ∈ B, x + y ≠ d) (distinct : Disjoint A B) :
    overlap (A ∪ B) d = overlap A d + overlap B d := by
  have parts : ((A ∪ B).filter fun x => x + d ∈ A ∪ B) =
      (A.filter fun x => x + d ∈ A) ∪ (B.filter fun x => x + d ∈ B) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨xA | xB, yA | yB⟩
      · exact Or.inl ⟨xA, yA⟩
      · have clash := cross x xA (x + d) yB
        rw [cancel_twice] at clash
        exact (clash rfl).elim
      · have clash := cross (x + d) yA x xB
        rw [add_comm (x + d) x, cancel_twice] at clash
        exact (clash rfl).elim
      · exact Or.inr ⟨xB, yB⟩
    · rintro (⟨ax, ay⟩ | ⟨bx, by'⟩)
      · exact ⟨Or.inl ax, Or.inl ay⟩
      · exact ⟨Or.inr bx, Or.inr by'⟩
  unfold overlap
  rw [parts]
  apply Finset.card_union_of_disjoint
  exact distinct.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem same_anchor_overlap (a d : Pos t) (offsets : Finset (Pos t)) :
    overlap (place a offsets) d = overlap offsets d := by
  unfold overlap
  have eq : (place a offsets).filter (fun x => x + d ∈ place a offsets) =
      place a (offsets.filter fun x => x + d ∈ offsets) := by
    ext x
    simp only [Finset.mem_filter, mem_place]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, eq⟩⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have e : q = p + d := by
        apply add_left_cancel (a := a)
        simpa only [add_assoc] using eq
      rwa [← e]
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p,hp,rfl⟩, ⟨p + d, hq, (add_assoc _ _ _).symm⟩⟩
  rw [eq, place, Finset.card_map]

end RSGPaper.ColorRemovalPlants

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.ColorRemovalCounts

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalPlants

variable {t : ℕ}

def across (A B : Finset (Pos t)) (d : Pos t) : Finset (Pos t) :=
  A.filter fun x => x+d ∈ B

theorem across_card (A B : Finset (Pos t)) (d : Pos t) :
    (across A B d).card = (across B A d).card := by
  apply Finset.card_bij (fun x _ => x+d)
  · intro x inside
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨second,by simpa only [cancel_twice,add_assoc,add_self,add_zero] using first⟩
  · intro x _ y _ equal
    exact add_right_cancel equal
  · intro y inside
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    have reverts : y+d+d = y := by rw [add_assoc,add_self,add_zero]
    exact ⟨y+d,Finset.mem_filter.mpr ⟨second,reverts.symm ▸ first⟩,reverts⟩

theorem across_bound (A B : Finset (Pos t)) (d : Pos t) : (across A B d).card ≤ B.card := by
  rw [across_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem split_overlap (A B : Finset (Pos t)) (disj : Disjoint A B) (d : Pos t) :
    overlap (A ∪ B) d = overlap A d + overlap B d + 2 * (across A B d).card := by
  classical
  have fmt :
      across (A ∪ B) (A ∪ B) d = (across A A d ∪ across A B d) ∪ (across B A d ∪ across B B d) := by
    ext x
    simp only [across,Finset.mem_filter,Finset.mem_union]
    tauto
  have disjTargets (X : Finset (Pos t)) : Disjoint (across X A d) (across X B d) :=
    Finset.disjoint_left.mpr fun x u v => (Finset.disjoint_left.mp disj)
      (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2
  have disjSources :
      Disjoint (across A A d ∪ across A B d) (across B A d ∪ across B B d) := by
    apply Finset.disjoint_left.mpr
    intro x fromA fromB
    have ha : x ∈ A := (Finset.mem_union.mp fromA).elim
      (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    have hb : x ∈ B := (Finset.mem_union.mp fromB).elim
      (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    exact (Finset.disjoint_left.mp disj) ha hb
  change (across (A ∪ B) (A ∪ B) d).card = (across A A d).card + (across B B d).card +
    2*(across A B d).card
  rw [fmt,Finset.card_union_of_disjoint disjSources,
    Finset.card_union_of_disjoint (disjTargets A),Finset.card_union_of_disjoint (disjTargets B),
    ← across_card A B d]
  omega

def differences (A : Finset (Pos t)) : Finset (Pos t) :=
  (A.product A).image fun p => p.1 + p.2

theorem differences_card (A : Finset (Pos t)) : (differences A).card ≤ A.card ^ 2 := by
  unfold differences
  have size : (A.product A).card = A.card * A.card := Finset.card_product A A
  exact Finset.card_image_le.trans (size.le.trans_eq (pow_two _).symm)

theorem diff_mem (A : Finset (Pos t)) (d : Pos t) :
    d ∈ differences A ↔ 0 < overlap A d := by
  rw [differences,Finset.mem_image,overlap,Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y⟩,inside,eq⟩
    obtain ⟨hX,hY⟩ := Finset.mem_product.mp inside
    refine ⟨x,Finset.mem_filter.mpr ⟨hX,?_⟩⟩
    rwa [← eq,cancel_twice]
  · rintro ⟨x,inside⟩
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    exact ⟨(x,x+d),Finset.mem_product.mpr ⟨first,second⟩,cancel_twice x d⟩

theorem place_count (a : Pos t) (A : Finset (Pos t)) : (place a A).card = A.card := by
  rw [place,Finset.card_map]

def basisNumbers (t : ℕ) : Finset (Pos t) := Finset.univ.image basisDir

theorem basisNumbers_card (t : ℕ) : (basisNumbers t).card ≤ t :=
  Finset.card_image_le.trans_eq (by simp)

def forbidden (A : Finset (Pos t)) : Finset (Pos t) := insert 0 (differences A ∪ basisNumbers t)

theorem forbidden_card (A : Finset (Pos t)) : (forbidden A).card ≤ 1 + A.card ^ 2 + t := by
  have a := Finset.card_insert_le 0 (differences A ∪ basisNumbers t)
  have b := Finset.card_union_le (differences A) (basisNumbers t)
  have c := differences_card A
  have d := basisNumbers_card t
  unfold forbidden
  omega

theorem extend_of_fresh (A offsets : Finset (Pos t)) (a : Pos t) (newSmall : offsets.card ≤ 2)
    (fresh : ∀ o ∈ offsets, ∀ p ∈ A, a+o+p ∉ forbidden A) :
    let B := place a offsets
    Disjoint A B ∧ (A ∪ B).card = A.card + offsets.card ∧
      (∀ j : Fin t, overlap (A ∪ B) (basisDir j) = overlap A (basisDir j) + overlap offsets (basisDir j)) ∧
      (∀ d ≠ 0, d ∉ basisNumbers t → overlap offsets d = 0 → overlap A d ≤ 4 → overlap (A ∪ B) d ≤ 4) := by
  let B := place a offsets
  have clear (d : Pos t) (prohibited : d ∈ forbidden A) : ∀ x ∈ A, ∀ y ∈ B, x+y ≠ d := by
    intro x inA y inB eq
    obtain ⟨o,inO,rfl⟩ := (mem_place a offsets y).mp inB
    have key : a+o+x = d := (add_comm _ _).trans eq
    exact fresh o inO x inA (key.symm ▸ prohibited)
  have distinct : Disjoint A B := by
    apply placed_disjoint a offsets A
    intro o inO p inP eq
    exact fresh o inO p inP (eq.symm ▸ Finset.mem_insert_self _ _)
  refine ⟨distinct,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint distinct,place_count]
  · intro j
    have prohibited : basisDir j ∈ forbidden A :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [same_side A B _ (clear _ prohibited) distinct,same_anchor_overlap]
  · intro d nonzero notBasis oldOffset oldBound
    by_cases overlapOld : overlap A d = 0
    · have cardSmall : B.card ≤ 2 := (place_count a offsets).trans_le newSmall
      have acrossSize := (across_bound A B d).trans cardSmall
      rw [split_overlap A B distinct,overlapOld,same_anchor_overlap,oldOffset]
      omega
    · have positive : d ∈ differences A := (diff_mem A d).mpr (by omega)
      rw [same_side A B d (clear d (Finset.mem_insert_of_mem (Finset.mem_union_left _ positive))) distinct,
        same_anchor_overlap,oldOffset,add_zero]
      exact oldBound

theorem room_for_step (M : ℕ) (A offsets : Finset (Pos t)) (small : A.card ≤ M)
    (newSmall : offsets.card ≤ 2)
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t)) :
    offsets.card * A.card * (forbidden A).card < Fintype.card (Pos t) := by
  apply lt_of_le_of_lt _ room
  apply Nat.mul_le_mul (Nat.mul_le_mul newSmall small)
  have lower := Nat.pow_le_pow_left small 2
  have upper := forbidden_card A
  omega

theorem extend (M : ℕ) (A offsets : Finset (Pos t)) (small : A.card ≤ M)
    (newSmall : offsets.card ≤ 2)
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t)) :
    ∃ a : Pos t, let B := place a offsets
      Disjoint A B ∧ (A ∪ B).card = A.card + offsets.card ∧
      (∀ j : Fin t, overlap (A ∪ B) (basisDir j) = overlap A (basisDir j) + overlap offsets (basisDir j)) ∧
      (∀ d ≠ 0, d ∉ basisNumbers t → overlap offsets d = 0 → overlap A d ≤ 4 → overlap (A ∪ B) d ≤ 4) := by
  obtain ⟨a,fresh⟩ := fresh_anchor offsets A (forbidden A) (room_for_step M A offsets small newSmall room)
  exact ⟨a,extend_of_fresh A offsets a newSmall fresh⟩

end RSGPaper.ColorRemovalCounts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalSchedule

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalPlants
open ColorRemovalCounts

variable {t : ℕ}

theorem basis_nonzero (i : Fin t) : basisDir i ≠ 0 := by
  intro h
  have eq := congrFun h i
  have impossible : (1 : ZMod 2) = 0 := by simpa [basisDir] using eq
  exact one_ne_zero impossible

theorem basis_injective : Function.Injective (@basisDir t) := by
  intro i j same
  by_contra ne
  have eq := congrFun same i
  have impossible : (1 : ZMod 2) = 0 := by simpa [basisDir,ne] using eq
  exact one_ne_zero impossible

def pattern (step : Option (Fin t)) : Finset (Pos t) :=
  match step with
  | none => {0}
  | some j => {0,basisDir j}

theorem pattern_card (step : Option (Fin t)) :
    (pattern step).card = if step.isSome then 2 else 1 := by
  cases step with
  | none => simp [pattern]
  | some i => simp [pattern,Ne.symm (basis_nonzero i)]

theorem pattern_overlap (step : Option (Fin t)) (d : Pos t) (nonzero : d ≠ 0) :
    overlap (pattern step) d = if step.map basisDir = some d then 2 else 0 := by
  classical
  cases step with
  | none =>
    have empty : across ({0} : Finset (Pos t)) {0} d = ∅ := by
      ext x
      simp only [across,Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      exact nonzero (by simpa using h)
    change (across ({0} : Finset (Pos t)) {0} d).card = _
    simp [empty]
  | some i =>
    by_cases eq : basisDir i = d
    · subst d
      have complete : across (pattern (some i)) (pattern (some i)) (basisDir i) = pattern (some i) := by
        ext y
        simp only [across,Finset.mem_filter,and_iff_left_iff_imp]
        intro inside
        rcases Finset.mem_insert.mp inside with rfl | single
        · simp [pattern]
        · have same : y = basisDir i := Finset.mem_singleton.mp single
          simp [same,pattern,add_self]
      change (across (pattern (some i)) (pattern (some i)) (basisDir i)).card = _
      rw [complete,pattern_card]
      simp
    · have no : across (pattern (some i)) (pattern (some i)) d = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨first,second⟩ := Finset.mem_filter.mp hx
        simp only [pattern, Finset.mem_insert, Finset.mem_singleton] at first second
        rcases first with rfl | rfl
        · rcases second with z | z
          · exact nonzero (by simpa using z)
          · exact eq (by simpa using z.symm)
        · rcases second with z | z
          · have clash := congrArg (basisDir i + ·) z
            rw [cancel_twice,add_zero] at clash
            exact eq clash.symm
          · have clash := congrArg (basisDir i + ·) z
            rw [cancel_twice,add_self] at clash
            exact nonzero clash
      change (across (pattern (some i)) (pattern (some i)) d).card = _
      simp [no,eq]

theorem nonbasis_zero (step : Option (Fin t)) (d : Pos t) (hd : d ≠ 0) (other : d ∉ basisNumbers t) :
    overlap (pattern step) d = 0 := by
  rw [pattern_overlap step d hd]
  apply if_neg
  cases step with
  | none => simp
  | some i =>
    intro eq
    have value : basisDir i = d := Option.some.inj eq
    exact other (value ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))

def added (schedule : List (Option (Fin t))) : ℕ :=
  (schedule.map fun step => (pattern step).card).sum

def basisAdded (schedule : List (Option (Fin t))) (i : Fin t) : ℕ :=
  (schedule.map fun step => overlap (pattern step) (basisDir i)).sum

theorem plant (M : ℕ) (A : Finset (Pos t)) (schedule : List (Option (Fin t)))
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t))
    (fits : A.card + added schedule ≤ M)
    (limited : ∀ d ≠ 0, d ∉ basisNumbers t → overlap A d ≤ 4) :
    ∃ B : Finset (Pos t), A ⊆ B ∧ B.card = A.card + added schedule ∧
      (∀ i : Fin t, overlap B (basisDir i) = overlap A (basisDir i) + basisAdded schedule i) ∧
      (∀ d ≠ 0, d ∉ basisNumbers t → overlap B d ≤ 4) := by
  induction schedule generalizing A with
  | nil => exact ⟨A,fun _ h => h,by simp [added],by simp [basisAdded],limited⟩
  | cons step rest ih =>
    have small : A.card ≤ M := (Nat.le_add_right _ _).trans fits
    have shape : (pattern step).card ≤ 2 := by rw [pattern_card]; split <;> decide
    obtain ⟨a,_,count,dirs,bound⟩ := extend M A (pattern step) small shape room
    let next := A ∪ place a (pattern step)
    have nextCount : next.card = A.card + (pattern step).card := count
    have nextFit : next.card + added rest ≤ M := by
      rw [nextCount,add_assoc]
      exact fits
    have nextBound (d : Pos t) (hd : d ≠ 0) (other : d ∉ basisNumbers t) :
        overlap next d ≤ 4 := bound d hd other (nonbasis_zero step d hd other) (limited d hd other)
    obtain ⟨B,subset,size,bases,good⟩ := ih next nextFit nextBound
    refine ⟨B,(Finset.subset_union_left (s₁ := A)).trans subset,?_,?_,good⟩
    · rw [size,nextCount,add_assoc]
      rfl
    · intro i
      rw [bases i,show overlap next (basisDir i) = _ from dirs i,
        add_assoc]
      rfl

end RSGPaper.ColorRemovalSchedule

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.ColorRemovalOverlapCriterion

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalCounts

variable {t : ℕ}

theorem zero_overlap (S : Finset (Pos t)) : overlap S 0 = S.card := by
  simp [overlap]

theorem overlap_criterion (S : Finset (Pos t)) (large : 2*(t+2) < S.card) (dim : 1 ≤ t)
    (named : ∀ i : Fin t, overlap S (basisDir i) = 2*(i.val+3))
    (others : ∀ d ≠ 0, d ∉ basisNumbers t → overlap S d ≤ 4) :
    IsolatedDirections S ∧ (∀ a, (∀ x, x+a ∈ S ↔ x ∈ S) → a = 0) := by
  have cap (i : Fin t) : 2*(i.val+3) ≤ 2*(t+2) := by have h := i.isLt; omega
  constructor
  · intro i a equal
    have ne : a ≠ 0 := by
      intro h
      rw [h,zero_overlap,named] at equal
      have upper := cap i
      omega
    by_cases basis : a ∈ basisNumbers t
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp basis
      rw [named,named] at equal
      have same : j = i := Fin.ext (by omega)
      rw [same]
    · have bound := others a ne basis
      rw [equal,named] at bound
      omega
  · intro a keeps
    have full : overlap S a = S.card := by
      unfold overlap
      have eq : (S.filter fun x => x+a ∈ S) = S := by
        ext x
        simp only [Finset.mem_filter,keeps,and_self]
      rw [eq]
    by_contra ne
    by_cases basis : a ∈ basisNumbers t
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp basis
      rw [named] at full
      have upper := cap i
      omega
    · have bound := others a ne basis
      rw [full] at bound
      omega

end RSGPaper.ColorRemovalOverlapCriterion

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.ColorRemovalPalette

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalCounts
open ColorRemovalSchedule
open ColorRemovalOverlapCriterion

variable {t : ℕ}

def pairs (indices : List (Fin t)) : List (Option (Fin t)) :=
  indices.flatMap fun i => List.replicate (i.val+3) (some i)

private theorem added_append (xs ys : List (Option (Fin t))) :
    added (xs++ys) = added xs + added ys := by
  simp [added,List.sum_append]

private theorem basisAdded_append (xs ys : List (Option (Fin t))) (i : Fin t) :
    basisAdded (xs++ys) i = basisAdded xs i + basisAdded ys i := by
  simp [basisAdded,List.sum_append]

private theorem added_repeat (j : Option (Fin t)) (n : ℕ) :
    added (List.replicate n j) = n * (pattern j).card := by
  induction n with
  | zero => simp [added,basisAdded]
  | succ n ih =>
    rw [List.replicate_succ]
    change (pattern j).card + added (List.replicate n j) = _
    rw [ih,Nat.succ_mul,add_comm]

private theorem basisAdded_repeat (j : Option (Fin t)) (i : Fin t) (n : ℕ) :
    basisAdded (List.replicate n j) i = n * overlap (pattern j) (basisDir i) := by
  induction n with
  | zero => simp [added,basisAdded]
  | succ n ih =>
    rw [List.replicate_succ]
    change overlap (pattern j) (basisDir i) + basisAdded (List.replicate n j) i = _
    rw [ih,Nat.succ_mul,add_comm]

theorem pairs_card_bound (indices : List (Fin t)) :
    added (pairs indices) ≤ (2*(t+2))*indices.length := by
  induction indices with
  | nil => simp [pairs,added]
  | cons i rest ih =>
    rw [pairs,List.flatMap_cons,added_append,added_repeat,pattern_card]
    change (i.val+3)*2 + added (pairs rest) ≤ 2*(t+2)*(rest.length+1)
    have above : (i.val+3)*2 ≤ 2*(t+2) := by have j := i.isLt; omega
    calc
      _ ≤ 2*(t+2) + (2*(t+2))*rest.length := Nat.add_le_add above ih
      _ = _ := by rw [Nat.mul_add (2*(t+2)) rest.length 1,Nat.mul_one,add_comm]

theorem basisAdded_pairs (indices : List (Fin t)) (i : Fin t) :
    basisAdded (pairs indices) i = (indices.map fun j => if j = i then 2*(i.val+3) else 0).sum := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    rw [pairs,List.flatMap_cons,basisAdded_append,basisAdded_repeat,
      pattern_overlap (some j) (basisDir i) (basis_nonzero i)]
    change (j.val+3) * (if some (basisDir j) = some (basisDir i) then 2 else 0) +
      basisAdded (pairs rest) i = _
    rw [ih,List.map_cons,List.sum_cons]
    by_cases equal : j = i
    · subst j
      simp [mul_comm]
    · have different : some (basisDir j) ≠ some (basisDir i) :=
        fun eq => equal (basis_injective (Option.some.inj eq))
      simp [different,equal]

private theorem list_sum_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Fin.sum_univ_succ,ih]
    rfl

theorem basisAdded_all (i : Fin t) :
    basisAdded (pairs (List.finRange t)) i = 2*(i.val+3) := by
  rw [basisAdded_pairs,list_sum_finRange]
  simp

theorem basisAdded_le (schedule : List (Option (Fin t))) (i : Fin t) :
    basisAdded schedule i ≤ added schedule := by
  induction schedule with
  | nil => rfl
  | cons j rest ih =>
    change overlap (pattern j) (basisDir i) + basisAdded rest i ≤ (pattern j).card + added rest
    exact Nat.add_le_add (Finset.card_filter_le _ _) ih

theorem labels {c M : ℕ} (dim : 1 ≤ t)
    (fit : 1 + (2*(t+2))*t + c ≤ M)
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t)) :
    ∃ S : Fin c → Finset (Pos t),
      (∀ i, 0 ∈ S i) ∧ (∀ i, (S i).card ≤ M) ∧
      Function.Injective (fun i => (S i).card) ∧
      (∀ i, IsolatedDirections (S i)) ∧
      (∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0) := by
  let schedule := pairs (List.finRange t)
  let seed : Finset (Pos t) := {0}
  have budget : seed.card + added schedule + c ≤ M := by
    change 1 + added schedule + c ≤ M
    have n := pairs_card_bound (List.finRange t : List (Fin t))
    rw [List.length_finRange] at n
    change added schedule ≤ _ at n
    omega
  have emptyOverlap (a : Pos t) (ha : a ≠ 0) : overlap seed a = 0 := by
    change overlap (pattern (none : Option (Fin t))) a = 0
    simpa using (pattern_overlap (none : Option (Fin t)) a ha)
  obtain ⟨base,contains,size,dirs,other⟩ := plant M seed schedule room
    (by omega) (fun d h _ => by rw [emptyOverlap d h]; decide)
  have above : 2*(t+2) < base.card := by
    let i : Fin t := ⟨t-1,by omega⟩
    have value := basisAdded_all i
    have bound := basisAdded_le schedule i
    change basisAdded schedule i = _ at value
    rw [value] at bound
    change 2*(t-1+3) ≤ added schedule at bound
    change base.card = 1+added schedule at size
    omega
  have has (i : Fin c) : ∃ S : Finset (Pos t), 0 ∈ S ∧ S.card = base.card + i.val + 1 ∧
      S.card ≤ M ∧ IsolatedDirections S ∧ (∀ a, (∀ x, x+a ∈ S ↔ x ∈ S) → a=0) := by
    let extra := List.replicate (i.val+1) (none : Option (Fin t))
    have num : added extra = i.val+1 := by
      rw [show extra = List.replicate (i.val+1) none from rfl,added_repeat,pattern_card]
      simp
    have cost : base.card + added extra ≤ M := by
      rw [num,size]
      have lt := i.isLt
      omega
    obtain ⟨S,member,count,overlaps,other⟩ := plant M base extra room cost other
    have listing (j : Fin t) : overlap S (basisDir j) = 2*(j.val+3) := by
      have absent : basisAdded extra j = 0 := by
        rw [show extra = List.replicate (i.val+1) none from rfl,basisAdded_repeat]
        have n := emptyOverlap (basisDir j) (basis_nonzero j)
        change overlap (pattern (none : Option (Fin t))) (basisDir j) = 0 at n
        rw [n,mul_zero]
      rw [overlaps j,absent,add_zero,dirs j,emptyOverlap _ (basis_nonzero j),zero_add]
      exact basisAdded_all j
    have big : 2*(t+2) < S.card := above.trans_le (Finset.card_le_card member)
    obtain ⟨isolated,nonperiodic⟩ := overlap_criterion S big dim listing other
    exact ⟨S,member (contains (Finset.mem_singleton_self 0)),by rw [count,num,add_assoc],
      count ▸ cost,isolated,nonperiodic⟩
  choose S root card sizes iso period using has
  refine ⟨S,root,sizes,?_ ,iso,period⟩
  intro i j same
  change (S i).card = (S j).card at same
  apply Fin.ext
  have iSize := card i
  have jSize := card j
  omega

end RSGPaper.ColorRemovalPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.ColorRemovalScale

open RSGRecognition
open ColorRemovalCounts
open ColorRemovalPalette

private theorem pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem pow_product {a b x y : ℕ} (ha : a ≤ 2^x) (hb : b ≤ 2^y) :
    a*b ≤ 2^(x+y) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem pow_sum {a b x : ℕ} (ha : a ≤ 2^x) (hb : b ≤ 2^x) :
    a+b ≤ 2^(x+1) := by
  rw [pow_succ]
  have h := Nat.add_le_add ha hb
  omega

theorem quantitative (n b c : ℕ) (wide : 5 ≤ n) (bSmall : b ≤ 2^n) (cSmall : c ≤ 2^n) :
    let t := 16*n
    let M := 1+(2*(t+2))*t+c
    4*b*M < Fintype.card (Pos t) ∧ 2*M*(1+M^2+t) < Fintype.card (Pos t) := by
  let t := 16*n
  let M := 1+(2*(t+2))*t+c
  change 4*b*M < Fintype.card (Pos t) ∧ 2*M*(1+M^2+t) < Fintype.card (Pos t)
  have count : Fintype.card (Pos t) = 2^t := by simp [Pos,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have tBound : t ≤ 2^(n+4) := by
    have nBound : n ≤ 2^n := Nat.lt_two_pow_self.le
    change 16*n ≤ _
    rw [add_comm n 4]
    exact pow_product (by decide : (16 : ℕ) ≤ 2^4) nBound
  have tPlus : t+2 ≤ 2^(n+5) := by
    have two : (2 : ℕ) ≤ 2^(n+4) := by
      rw [← pow_one 2] at *
      exact pow_mono (by omega)
    exact pow_sum tBound two
  have markers := pow_product (pow_product (by decide : (2 : ℕ) ≤ 2^1) tPlus) tBound
  rw [show 1+(n+5)+(n+4) = 2*n+10 by omega] at markers
  have mBound : M ≤ 2^(2*n+12) := by
    have first : 1+(2*(t+2))*t ≤ 2^(2*n+11) :=
      pow_sum (Nat.one_le_pow _ _ (by decide)) markers
    have second := pow_sum first (cSmall.trans (pow_mono (by omega : n ≤ 2*n+11)))
    exact second
  have square : M^2 ≤ 2^(4*n+24) := by
    rw [pow_two,show 4*n+24 = (2*n+12)+(2*n+12) by omega]
    exact pow_product mBound mBound
  have expression : 1+M^2+t ≤ 2^(4*n+26) := by
    have half : 1+M^2 ≤ 2^(4*n+25) :=
      pow_sum (Nat.one_le_pow _ _ (by decide)) square
    exact pow_sum half (tBound.trans (pow_mono (by omega : n+4 ≤ 4*n+25)))
  have fibers := pow_product (pow_product (by decide : (4 : ℕ) ≤ 2^2) bSmall) mBound
  have forbidden := pow_product (pow_product (by decide : (2 : ℕ) ≤ 2^1) mBound) expression
  rw [count]
  constructor
  · apply fibers.trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    change 2+n+(2*n+12) < 16*n
    omega
  · apply forbidden.trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    change 1+(2*n+12)+(4*n+26) < 16*n
    omega

theorem enough_labels (n b c : ℕ) (wide : 5 ≤ n) (bSmall : b ≤ 2^n) (cSmall : c ≤ 2^n) :
    let t := 16*n
    let M := 1+(2*(t+2))*t+c
    2*b*M < Fintype.card (Pos t) ∧
      ∃ S : Fin c → Finset (Pos t),
        (∀ i, 0 ∈ S i) ∧ (∀ i, (S i).card ≤ M) ∧
        Function.Injective (fun i => (S i).card) ∧
        (∀ i, ColorRemovalRigidity.IsolatedDirections (S i)) ∧
        (∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a=0) := by
  dsimp only
  have h := quantitative n b c wide bSmall cSmall
  constructor
  · apply Nat.lt_of_le_of_lt _ h.1
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))
  · exact labels (by omega) le_rfl h.2

end RSGPaper.ColorRemovalScale

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.ColorRemovalExistence

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalProperties
open ColorRemovalSchedule
open ColorRemovalCompatible
open ColorRemovalScale
open ColorRemovalRigidity

variable {U : Type} [Fintype U] {c : ℕ}

theorem finite_color_removal_with_action (B : Palette U c) (n : ℕ) (wide : 5 ≤ n)
    (baseSize : Fintype.card U ≤ 2^n) (colors : c ≤ 2^n)
    (connectedBase : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v) :
    ∃ S : Fin c → Finset (Pos (16*n)),
      (graph B S).Connected ∧
      ((baseGraph B).IsBipartite → (graph B S).IsBipartite ∧ NoNontrivialModule (graph B S)) ∧
      (∃ e : colored B × SideAction (16*n) ≃* GraphAut (graph B S),
        ∀ p, (e p).val = p.2.on p.1.val) ∧
      ((∀ u v, ∃ π : colored B, π.val u = v) → IsVertexTransitive (graph B S)) ∧
      ∀ k : IndexKind, HasSystem (graph B S) k ↔
        ∃ σ : IdxType (baseGraph B) k → GraphAut (baseGraph B),
          IsSystem (baseGraph B) k σ ∧ ∀ a, (σ a).val ∈ colored B := by
  obtain ⟨gap,S,zero,sizes,distinct,isolated,period⟩ :=
    enough_labels n (Fintype.card U) c wide baseSize colors
  let w : Fin (16*n) := ⟨0,by omega⟩
  have flag : basisDir w ≠ 0 := basis_nonzero w
  refine ⟨S,ColorRemovalProperties.connected B S zero connectedBase,?_,?_,
    ColorRemovalCompatible.transitive B S,?_⟩
  · rintro ⟨χ⟩
    let f (u : U) : Bool := finTwoEquiv (χ u)
    have proper (u v : U) (edge : (baseGraph B).Adj u v) : f u ≠ f v :=
      finTwoEquiv.injective.ne (χ.valid edge)
    exact ⟨bipartite B S f proper,no_module B S zero connectedBase f proper _ sizes gap period neighbors⟩
  · exact ⟨productEquiv B S _ sizes gap zero distinct isolated period connectedBase neighbors,fun _ => rfl⟩
  · exact has_system_iff B S _ sizes gap zero distinct isolated period connectedBase neighbors (basisDir w) flag

end RSGPaper.ColorRemovalExistence

end

theorem solution :
∀ {U : Type} [inst : Fintype U] {c : ℕ} (B : RSGPaper.ColorRemovalGraph.Palette U c) (n : ℕ),
  5 ≤ n →
    Fintype.card U ≤ 2 ^ n →
      c ≤ 2 ^ n →
        (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
          (∀ (u : U), ∃ v, (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
            ∃ S : Fin c → Finset (RSGPaper.Pos (16 * n)),
              (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                    (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                      RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                  (∃ e : RSGPaper.ColorRemovalAction.colored B × RSGPaper.ColorRemovalGroup.SideAction (16 * n) ≃* RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S),
                      ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n)),
                        (e p).val = p.2.on p.1.val) ∧
                    ((∀ (u v : U), ∃ π : RSGPaper.ColorRemovalAction.colored B, π.val u = v) →
                        RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                      ∀ (k : RSGPaper.IndexKind),
                        RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                          ∃ σ,
                            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                              ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := RSGPaper.ColorRemovalExistence.finite_color_removal_with_action
#print axioms solution
