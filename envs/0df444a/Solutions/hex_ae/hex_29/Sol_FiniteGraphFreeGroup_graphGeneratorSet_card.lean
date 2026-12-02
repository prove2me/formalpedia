-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphGeneratorSet_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:01:20.948041+00:00
-- url     : https://prove2.me/submissions/0e828a18-09a6-4247-9f88-818e8796b179

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Theorems.hex_e4.hex_01.Thm_FiniteGraphFreeGroup_symmetrified_tree_set_card

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    Fintype.card (graphGeneratorSet root) =
      edgeCount (V := V) + 1 - vertexCount (V := V) := by
  classical
  let G := IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)
  let T := graphTree root
  let S : Set (Quiver.Total G) :=
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  letI : Fintype S := setSubtypeFintype S
  letI : Fintype (Sᶜ : Set (Quiver.Total G)) := setSubtypeFintype Sᶜ
  have hGcard : Fintype.card G = Fintype.card V :=
    Fintype.card_congr generatorObjEquiv
  have hS : Fintype.card S = Fintype.card V - 1 := by
    letI : Arborescence (graphTree root) :=
      @geodesicArborescence
        (Symmetrify (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        ((Quiver.FreeGroupoid.of V).obj root)
        (rootedConnectedFree root)
    have hS' := symmetrified_tree_set_card T
    rw [hGcard] at hS'
    simpa [S, T] using hS'
  have htotal : Fintype.card (Quiver.Total G) = Fintype.card (Quiver.Total V) :=
    Fintype.card_congr generatorTotalEquiv
  have hcomp : Fintype.card (Sᶜ : Set (Quiver.Total G)) =
      Fintype.card (Quiver.Total G) - Fintype.card S := by
    exact @Fintype.card_subtype_compl _ _ (fun e : Quiver.Total G => e ∈ S)
      (setSubtypeFintype S) (setSubtypeFintype Sᶜ)
  have htreele : Fintype.card S ≤ Fintype.card (Quiver.Total G) := by
    exact Fintype.card_subtype_le _
  have htreele' : Fintype.card V - 1 ≤ Fintype.card (Quiver.Total V) := by
    rw [← hS, ← htotal]
    exact htreele
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  change Fintype.card (Sᶜ : Set (Quiver.Total G)) =
    edgeCount (V := V) + 1 - vertexCount (V := V)
  rw [hcomp, htotal, hS]
  change Fintype.card (Quiver.Total V) - (Fintype.card V - 1) =
    Fintype.card (Quiver.Total V) + 1 - Fintype.card V
  omega
end FiniteGraphFreeGroup
