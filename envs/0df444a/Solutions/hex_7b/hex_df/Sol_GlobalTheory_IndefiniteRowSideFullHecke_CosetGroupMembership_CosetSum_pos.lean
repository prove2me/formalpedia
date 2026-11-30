-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership.CosetSum.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:47:27.618114+00:00
-- url     : https://prove2.me/submissions/c7366471-2c46-4588-a821-050fe6fa3cb7

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
namespace CosetSum
theorem _root_.solution {G : Type} [Group G] {Γ K : Subgroup G} {m : ℝ} (h : CosetSum Γ K m) : 0 < m := by
  obtain ⟨h1, h2, h3⟩ := h
  letI : Fintype (ClassSet Γ K) := Fintype.ofFinite _
  haveI : Nonempty (ClassSet Γ K) := ⟨DoubleCoset.mk Γ K 1⟩
  have hb : Function.Bijective
      (fun c : ClassSet Γ K => (DoubleCoset.mk Γ K (Quotient.out c) : ClassSet Γ K)) := by
    have : (fun c : ClassSet Γ K => (DoubleCoset.mk Γ K (Quotient.out c) : ClassSet Γ K)) = id := by
      funext c
      exact Quotient.out_eq' c
    rw [this]
    exact Function.bijective_id
  rw [← h3 _ _ hb]
  refine Finset.sum_pos (fun c _ => ?_) Finset.univ_nonempty
  haveI := h2 (Quotient.out c)
  exact inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
end CosetSum
end GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
