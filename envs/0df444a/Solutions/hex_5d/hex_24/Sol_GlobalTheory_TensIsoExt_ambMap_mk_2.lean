-- Prove2me | solution 2 for GlobalTheory.TensIsoExt.ambMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:03:26.818892+00:00
-- url     : https://prove2.me/submissions/9c05fcee-2558-4286-b717-33f278ba0b7d

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.TensIsoExt
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
variable {O G : Type} [CommRing O] [Group G]
variable {A B C : Type} [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]
  [AddCommGroup C] [Module O C]
theorem solution {π : Representation O G A} {π' : Representation O G B} (f : A →ₗ[O] B)
    (hf : ∀ g m, f (π g m) = π' g (f m)) (u : G → A) :
    ambMap f hf (Submodule.Quotient.mk u) = Submodule.Quotient.mk (fun g => f (u g)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ambMap; try unfold Submodule.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
