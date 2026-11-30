-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveExport.verified
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:55:57.563029+00:00
-- url     : https://prove2.me/submissions/e9f21443-9bb2-4f20-8024-cd214ee9ec83

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_81.hex_40.Thm_RSGPaper_QuarticEffectiveExport_generates
import Theorems.hex_88.hex_8a.Thm_RSGPaper_QuarticEffectiveGraph_structure_of_graph
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGPaper.EIGGraphWord

open RSGRecognition

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def conjugate (e : G ≃g H) : GraphAut G →* GraphAut H where
  toFun f := ⟨e.symm.toEquiv.trans (f.val.trans e.toEquiv), fun x y =>
    e.map_rel_iff.trans ((f.property _ _).trans e.symm.map_rel_iff)⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e (f.val (g.val (e.symm x))) = e (f.val (e.symm (e (g.val (e.symm x)))))
    rw [e.symm_apply_apply]

theorem conjugate_apply (e : G ≃g H) (g : GraphAut G) (x : W) :
    (conjugate e g).val x = e (g.val (e.symm x)) := rfl

theorem transitive_iso (e : G ≃g H) (h : IsVertexTransitive G) : IsVertexTransitive H := by
  intro x y
  obtain ⟨f, image⟩ := h (e.symm x) (e.symm y)
  refine ⟨conjugate e f, ?_⟩
  rw [conjugate_apply, image, e.apply_symm_apply]

theorem image_module (e : G ≃g H) (M : Set V) (valid : IsModule G M) : IsModule H (e '' M) := by
  intro x outside
  have outside_orig : e.symm x ∉ M := fun inside => outside ⟨e.symm x, inside, e.apply_symm_apply x⟩
  rcases valid (e.symm x) outside_orig with all | none
  · left
    rintro _ ⟨y, member, rfl⟩
    have edge := e.map_rel_iff.mpr (all y member)
    rwa [e.apply_symm_apply] at edge
  · right
    rintro _ ⟨y, member, rfl⟩ edge
    apply none y member
    apply e.map_rel_iff.mp
    simpa only [RelIso.apply_symm_apply] using edge

theorem prime_iso (e : G ≃g H) (h : NoNontrivialModule G) : NoNontrivialModule H := by
  intro M isModule
  have valid := image_module e.symm M isModule
  rcases h (e.symm '' M) valid with few | all
  · left
    rwa [Set.ncard_image_of_injective M e.symm.injective] at few
  · right
    apply Set.eq_univ_of_forall
    intro x
    have member : e.symm x ∈ e.symm '' M := by rw [all]; exact Set.mem_univ _
    obtain ⟨y, hy, equal⟩ := member
    rwa [← e.symm.injective equal]

end RSGPaper.EIGGraphWord

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticVertexNumbers

open ChartNumericInput

variable {U : Type}

def graphIso (ch : BinaryChart U) (G : SimpleGraph U) : G ≃g graph ch G where
  toEquiv := vertexIndex ch
  map_rel_iff' := by
    intro u v
    change G.Adj ((vertexIndex ch).symm (vertexIndex ch u)) ((vertexIndex ch).symm (vertexIndex ch v)) ↔ G.Adj u v
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem chart_reads (ch : BinaryChart U) (g : Equiv.Perm U) (present : InChart ch g) :
    InChart (chart ch) ((vertexIndex ch).permCongr g) := by
  obtain ⟨a,f,h⟩ := present
  refine ⟨a,f,?_⟩
  intro x
  let e := vertexIndex ch
  change ch.coord (e.symm (e (g (e.symm (e (ch.coord.symm x)))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact h x

end RSGPaper.QuarticVertexNumbers

end

section

set_option autoImplicit false

namespace RSGPaper.SystemRelabel

open RSGRecognition
open EIGGraphWord

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def index (e : G ≃g H) : (k : IndexKind) → IdxType G k ≃ IdxType H k
  | .vertex => e.toEquiv
  | .edge => e.mapEdgeSet
  | .full => e.toEquiv.sumCongr e.mapEdgeSet

private theorem edgeVal (e : G ≃g H) (d : G.edgeSet) :
    (e.mapEdgeSet d).val = Sym2.map e d.val := rfl

private theorem edgeAction (f : GraphAut G) (d : G.edgeSet) :
    (edgeImage G f d).val = Sym2.map f.val d.val := rfl

theorem action (e : G ≃g H) (k : IndexKind) (f : GraphAut G) (a : IdxType G k) :
    actK H k (conjugate e f) (index e k a) = index e k (actK G k f a) := by
  have vertex (x : V) : (conjugate e f).val (e x) = e (f.val x) := by
    rw [conjugate_apply,e.symm_apply_apply]
  have edge (d : G.edgeSet) : edgeImage H (conjugate e f) (e.mapEdgeSet d) =
      e.mapEdgeSet (edgeImage G f d) := by
    apply Subtype.ext
    rw [edgeAction,edgeVal,edgeVal,edgeAction,Sym2.map_map,Sym2.map_map]
    congr 1
    funext x
    exact vertex x
  cases k with
  | vertex => exact vertex a
  | edge => exact edge a
  | full =>
    cases a with
    | inl x => exact congrArg Sum.inl (vertex x)
    | inr d => exact congrArg Sum.inr (edge d)

theorem valid (e : G ≃g H) (k : IndexKind) (f : GraphAut G) (a : IdxType G k)
    (h : ValidAt G (toIndex G k a) f) : ValidAt H (toIndex H k (index e k a)) (conjugate e f) := by
  have powers (a : Index G) (h : ValidAt G a f) :
      conjugate e f * conjugate e f = 1 ∧ conjugate e f ≠ 1 := by
    refine ⟨by rw [← map_mul,h.1,map_one],?_⟩
    intro eq
    apply h.2.1
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have at_x := congrArg (fun p : GraphAut H => p.val (e x)) eq
    change (conjugate e f).val (e x) = e x at at_x
    rw [conjugate_apply,e.symm_apply_apply] at at_x
    exact e.injective at_x
  have vertex (x : V) (h : ValidAt G (.inl x) f) : ValidAt H (.inl (e x)) (conjugate e f) := by
    obtain ⟨order,nontrivial⟩ := powers _ h
    refine ⟨order,nontrivial,?_,?_⟩
    · rw [conjugate_apply,e.symm_apply_apply,h.2.2.1]
    · intro y adj eq
      have adjacent : G.Adj x (e.symm y) := e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using adj)
      apply h.2.2.2 _ adjacent
      apply e.injective
      simpa only [conjugate_apply,e.apply_symm_apply] using eq
  have edge (d : G.edgeSet) (h : ValidAt G (.inr d) f) :
      ValidAt H (.inr (e.mapEdgeSet d)) (conjugate e f) := by
    obtain ⟨order,nontrivial⟩ := powers _ h
    refine ⟨order,nontrivial,?_⟩
    intro u v endpoints
    have pair : s(e.symm u,e.symm v) = d.val := by
      have mapped := congrArg (fun x : G.edgeSet => x.val) (e.mapEdgeSet.symm_apply_apply d)
      change Sym2.map e.symm (e.mapEdgeSet d).val = d.val at mapped
      rwa [← endpoints,Sym2.map_mk] at mapped
    obtain ⟨swappedU,swappedV⟩ := h.2.2 _ _ pair
    constructor
    · rw [conjugate_apply,swappedU,e.apply_symm_apply]
    · rw [conjugate_apply,swappedV,e.apply_symm_apply]
  cases k with
  | vertex => exact vertex a h
  | edge => exact edge a h
  | full =>
    cases a with
    | inl x => exact vertex x h
    | inr d => exact edge d h

theorem system (e : G ≃g H) (k : IndexKind) (has : HasSystem G k) : HasSystem H k := by
  obtain ⟨σ,good,loos⟩ := has
  let τ (a : IdxType H k) := conjugate e (σ ((index e k).symm a))
  refine ⟨τ,?_,?_⟩
  · intro a
    obtain ⟨a,rfl⟩ := (index e k).surjective a
    simpa [τ] using valid e k _ a (good a)
  · intro a b
    obtain ⟨a,rfl⟩ := (index e k).surjective a
    obtain ⟨b,rfl⟩ := (index e k).surjective b
    simp only [τ,Equiv.symm_apply_apply,action,← map_mul,loos]

theorem hasSystem (e : G ≃g H) (k : IndexKind) : HasSystem G k ↔ HasSystem H k :=
  ⟨system e k,system e.symm k⟩

theorem isRSG (e : G ≃g H) : IsRSG G ↔ IsRSG H := hasSystem e .full

def autEquiv (e : G ≃g H) : GraphAut G ≃* GraphAut H :=
  { conjugate e with
    invFun := conjugate e.symm
    left_inv := by
      intro g
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change e.symm (e (g.val (e.symm (e x)))) = g.val x
      rw [e.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      intro g
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change e (e.symm (g.val (e (e.symm x)))) = g.val x
      rw [e.apply_symm_apply,e.apply_symm_apply] }

theorem bipartite (e : G ≃g H) (h : G.IsBipartite) : H.IsBipartite := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun x => c (e.symm x),fun {_ _} h => c.valid (e.symm.map_rel_iff.mpr h)⟩⟩

def permHom (e : V ≃ W) : Equiv.Perm V →* Equiv.Perm W where
  toFun := e.permCongr
  map_one' := by
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' f g := by
    apply Equiv.ext
    intro x
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]

theorem group_image (e : G ≃g H) : (GraphAut G).map (permHom e.toEquiv) = GraphAut H := by
  apply le_antisymm
  · rintro g ⟨u,inside,rfl⟩
    exact (autEquiv e ⟨u,inside⟩).property
  · intro g inside
    obtain ⟨u,eq⟩ := (autEquiv e).surjective ⟨g,inside⟩
    exact ⟨u.val,u.property,congrArg Subtype.val eq⟩

theorem generator_image (e : G ≃g H) (gs : List (Equiv.Perm V))
    (generates : Subgroup.closure {g | g ∈ gs} = GraphAut G) :
    Subgroup.closure {g | g ∈ gs.map e.toEquiv.permCongr} = GraphAut H := by
  have image : {g | g ∈ gs.map e.toEquiv.permCongr} = permHom e.toEquiv '' {g | g ∈ gs} := by
    ext g
    exact List.mem_map
  rw [image,← MonoidHom.map_closure,generates,group_image]

end RSGPaper.SystemRelabel

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

private theorem chart_transport {V : Type} (ch : BinaryChart V) (G : SimpleGraph V)
    (covers : ∀ g ∈ GraphAut G, InChart ch g) :
    ∀ g ∈ GraphAut (QuarticVertexNumbers.graph ch G), InChart (QuarticVertexNumbers.chart ch) g := by
  let N := QuarticVertexNumbers.graph ch G
  let A := SystemRelabel.autEquiv (QuarticVertexNumbers.graphIso ch G)
  intro g inside
  obtain ⟨old,pre⟩ := A.surjective ⟨g,inside⟩
  have eq : (QuarticVertexNumbers.vertexIndex ch).permCongr old.val = g :=
    congrArg (fun p : GraphAut N => p.val) pre
  rw [← eq]
  exact QuarticVertexNumbers.chart_reads ch old.val (covers _ old.property)

theorem verified_proved (clauses : List (Clause side)) (labels fuel : Word)
    (labelWidth : labels.length = 2^labelDimension side) (width : fuel.length = TableWidth side)
    (positive : 0 < side) (active : QuarticCanonicalWitness.NonemptyClauses clauses) :
    let G := numbered clauses labels
    let C := numberedChart side
    let gs := numberedGenerators clauses fuel width
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
      HasSystem G .vertex ∧ HasSystem G .edge ∧ (∀ g ∈ GraphAut G, InChart C g) ∧
      Subgroup.closure {g | g ∈ gs} = GraphAut G ∧
      (IsRSG G ↔ ∃ w, QuarticSufficiency.Satisfies clauses w) := by
  let G := numbered clauses labels
  let e : graph labels clauses ≃g G := QuarticVertexNumbers.graphIso (chart side) (graph labels clauses)
  let A : GraphAut (graph labels clauses) ≃* GraphAut G := SystemRelabel.autEquiv e
  obtain ⟨connected,trans,bip,prime,two,nil,vertices,edges,charted,sat⟩ :=
    structure_of_graph labels clauses labelWidth positive active
  have groupTwo : IsPGroup 2 (GraphAut G) := two.of_surjective A.toMonoidHom A.surjective
  have groupNil : Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ := by
    rw [← Subgroup.comap_upperCentralSeries A.symm, nil,Subgroup.comap_top]
  refine ⟨connected.map e.toHom e.toEquiv.surjective,EIGGraphWord.transitive_iso e trans,
    SystemRelabel.bipartite e bip,EIGGraphWord.prime_iso e prime,groupTwo,groupNil,
    SystemRelabel.system e .vertex vertices,SystemRelabel.system e .edge edges,
    chart_transport (chart side) (graph labels clauses) charted,
    SystemRelabel.generator_image e _ (generates clauses labels fuel labelWidth width),
    (SystemRelabel.isRSG e).symm.trans sat⟩

end RSGPaper.QuarticEffectiveExport

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      0 < side →
        RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
          have G := RSGPaper.QuarticEffectiveExport.numbered clauses labels;
          have C := RSGPaper.QuarticEffectiveExport.numberedChart side;
          have gs := RSGPaper.QuarticEffectiveExport.numberedGenerators clauses fuel width;
          G.Connected ∧
            RSGPaper.IsVertexTransitive G ∧
              G.IsBipartite ∧
                RSGPaper.NoNontrivialModule G ∧
                  IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                    Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                        RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                          (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart C g) ∧
                            Subgroup.closure
                                  {g : Equiv.Perm (Fin (RSGPaper.QuarticEffectiveExport.vertexCount side)) | g ∈ gs} =
                                RSGRecognition.GraphAut G ∧
                              (RSGRecognition.IsRSG G ↔
                                ∃ (w :
                                  RSGPaper.QuarticGraphSteps.Channel →
                                    RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                                  RSGPaper.QuarticSufficiency.Satisfies clauses w) := by
  exact RSGPaper.QuarticEffectiveExport.verified_proved
#print axioms solution
