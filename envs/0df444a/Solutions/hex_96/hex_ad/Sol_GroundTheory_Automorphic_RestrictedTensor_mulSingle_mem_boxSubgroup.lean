-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.mulSingle_mem_boxSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:42:05.129366+00:00
-- url     : https://prove2.me/submissions/8e483df2-6152-4125-92ba-8cd0718619cd

import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_77.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Restricted
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_29.hex_7d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TotallyDisconnectedSpaceRestrictedProduct
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
omit [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
  hKo hKc
theorem _root_.solution [DecidableEq ι] {K' : ∀ v, Subgroup (G v)} {a : ι} {k : G a}
    (hk : k ∈ K' a) :
    RestrictedProduct.mulSingle K a k ∈ boxSubgroup K K'  := by
  intro w
  by_cases h : w = a
  · subst h
    simpa [RestrictedProduct.mulSingle_eq_same] using hk
  · have h1 : (RestrictedProduct.mulSingle K a k) w = 1 := by
      first
        | exact RestrictedProduct.mulSingle_eq_of_ne _ h
        | simp [Pi.mulSingle_eq_of_ne h]
        | (rw [RestrictedProduct.mulSingle_apply]; simp [h])
    rw [h1]; exact (K' w).one_mem

