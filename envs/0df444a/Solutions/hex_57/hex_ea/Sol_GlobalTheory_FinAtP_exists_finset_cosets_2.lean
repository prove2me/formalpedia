-- Prove2me | solution 2 for GlobalTheory.FinAtP.exists_finset_cosets
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:32:55.198761+00:00
-- url     : https://prove2.me/submissions/4f202571-601d-4fa7-8120-2e8d9fc4abea

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulNormLeOne
import Definitions.hex_82.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceKq
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_CongruenceIndex_exists_finset_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.FinAtP
variable {p : ℕ} [Fact p.Prime]
theorem _root_.solution {H : Type} [Group H] (K₀ K : Subgroup H) (hK : K.relIndex K₀ ≠ 0) :
    ∃ T : Finset H, ∀ k ∈ K₀, ∃ t ∈ T, ∃ k' ∈ K, k = t * k' := by
  classical
  haveI : (K.subgroupOf K₀).FiniteIndex := ⟨hK⟩
  haveI : Fintype (K₀ ⧸ K.subgroupOf K₀) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun q : K₀ ⧸ K.subgroupOf K₀ => ((Quotient.out q : K₀) : H)), ?_⟩
  intro k hk
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf K₀) ⟨k, hk⟩
  refine ⟨(((QuotientGroup.mk ⟨k, hk⟩ : K₀ ⧸ K.subgroupOf K₀).out : K₀) : H),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ((h : K₀) : H)⁻¹, ?_, ?_⟩
  · exact K.inv_mem (Subgroup.mem_subgroupOf.1 h.2)
  · rw [hh]; simp
