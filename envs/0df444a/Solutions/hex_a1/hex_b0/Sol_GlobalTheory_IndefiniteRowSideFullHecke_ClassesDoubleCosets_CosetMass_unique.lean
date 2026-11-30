-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets.CosetMass.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:22.425055+00:00
-- url     : https://prove2.me/submissions/fc321716-ea1f-4f90-9d3d-2b2134f26296

import Mathlib
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets
namespace CosetMass
theorem _root_.solution {G : Type} [Group G] {Γ K : Subgroup G} {m m' : ℝ}
    (h : CosetMass Γ K m) (h' : CosetMass Γ K m') : m = m' := by
  haveI := h.1
  letI := Fintype.ofFinite (ClassSet Γ K)
  have hs : ∀ c : ClassSet Γ K, DoubleCoset.mk Γ K (Quotient.out c) = c := fun c => Quotient.out_eq' c
  rw [← h.2.2 _ hs, ← h'.2.2 _ hs]
end CosetMass
end GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets
