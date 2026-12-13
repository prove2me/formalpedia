-- Prove2me | solution 2 for GroundTheory.ProfCoh.tateCompactDualityMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:44:20.052248+00:00
-- url     : https://prove2.me/submissions/0353090b-e435-4ec8-a893-fcf3d7625a84

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_ProfiniteCohomology_RealPlaces_CupSequence
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
theorem solution (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ}
    (h : r + s = m) (t : tateCompactCohomologyRes φ ψ D m →+ ZMod n) (M : Rep.{u} k G)
    [IsDiscreteRep M] [IsDiscreteRep (dualRep D M)] (x : cohomology M r)
    (y : tateCompactCohomologyRes φ ψ (dualRep D M) s) :
    tateCompactDualityMap φ ψ D h t M x y =
      t (tateCompactCupRes φ ψ (dualEvalPairing D M) ((Nat.add_comm s r).trans h) y x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold tateCompactDualityMap; try unfold tateCompactCupRes; try unfold dualEvalPairing; first | rfl | simp_all | ring | omega | grind | aesop)
