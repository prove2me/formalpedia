-- Prove2me | solution 1 for PI.LocHaarRRW.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:10.234654+00:00
-- url     : https://prove2.me/submissions/140ad391-641a-4c3f-9aa0-5381123f99d0

import Mathlib
import Definitions.hex_62.hex_84.Def_Formalism_PeriodIntegrals_LocHaarRR
import Definitions.hex_40.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_IntegralMemNhdsAndSubsetCompactOfFinrankTwo
import Definitions.hex_2a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_MemOrdR
import Theorems.hex_36.hex_c6.Thm_PI_LocHaarRRW_mem_ordR
import Theorems.hex_98.hex_fc.Thm_PI_LocHaarRRW_ordR_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_44.Thm_P2M_PI_LocHaarRRW_isOpen_integer__dcfbdcec8b15
import Theorems.hex_ba.hex_1d.Thm_PI_LocHaarRRW_exists_haar_of_subgroup
import Theorems.hex_9d.hex_be.Thm_PI_LocHaarRRW_integral_mem_nhds_and_subset_compact_of_finrank_two
import Theorems.hex_ee.hex_c4.Thm_PI_LocHaarRRW_isCompact_integer
import Theorems.hex_7c.hex_9b.Thm_PI_LocHaarRRW_sigmaCompactSpace_lf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory Topology IsDedekindDomain NumberField
open PI PI.LocHaarRRW
namespace PI.LocHaarRRW
theorem _root_.solution : PI.LocHaarRR.Target := by
  intro F E _ _ _ _ _ sig p A hred
  haveI := A.lf
  haveI := A.top
  haveI := A.borel
  haveI := A.char0
  haveI := A.free
  haveI : IsTopologicalAddGroup A.Ep := IsModuleTopology.topologicalAddGroup A.Fp A.Ep
  haveI := sigmaCompactSpace_lf A.Fp
  rcases hs : A.split with _ | sg
  · obtain ⟨H, h0, C, hC, hOC⟩ := integral_mem_nhds_and_subset_compact_of_finrank_two A.rank A.O A.O_def
    haveI : SigmaCompactSpace A.Ep := H.symm.isClosedEmbedding.sigmaCompactSpace
    have hR : PI.LocHaarRR.RR A = (A.O : Set A.Ep) := by simp [PI.LocHaarRR.RR, hs]
    rw [hR]
    exact exists_haar_of_subgroup A.O.toAddSubgroup h0 hC hOC
  · have hR : PI.LocHaarRR.RR A = (PI.LocHaarRR.ordR sg : Set A.Ep) := by
      simp [PI.LocHaarRR.RR, hs]
    rw [hR]
    let H : A.Fp × A.Fp ≃ₜ A.Ep := homeoOfLin sg.e.symm.toLinearEquiv
    have hH : ∀ y, sg.e (H y) = y := fun y => sg.e.apply_symm_apply y
    have hH' : ∀ x, H (sg.e x) = x := fun x => sg.e.symm_apply_apply x
    haveI : SigmaCompactSpace A.Ep := H.symm.isClosedEmbedding.sigmaCompactSpace
    have hq0 : (sg.q : A.Fp) ≠ 0 := fun h => sg.q_irr.ne_zero (Subtype.ext h)
    let Q : Set A.Fp := (fun y : A.Fp => (sg.q : A.Fp) * y) '' (𝒪[A.Fp] : Set A.Fp)
    have hQ : IsOpen Q := (Homeomorph.mulLeft₀ (sg.q : A.Fp) hq0).isOpenMap _ (isOpen_integer' _)
    refine exists_haar_of_subgroup (PI.LocHaarRR.ordR sg).toAddSubgroup ?_
      (((isCompact_integer _).prod (isCompact_integer _)).image H.continuous) ?_
    · rw [mem_nhds_iff]
      refine ⟨H '' (Q ×ˢ Q), ?_, H.isOpenMap _ (hQ.prod hQ), ⟨(0, 0), ⟨⟨0, zero_mem _, by simp⟩,
        ⟨0, zero_mem _, by simp⟩⟩, by have h00 := hH' 0; rw [map_zero] at h00; exact h00⟩⟩
      rintro _ ⟨⟨_, _⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl⟩
      have h1 : (sg.e (H ((sg.q : A.Fp) * u, (sg.q : A.Fp) * v))).1 ∈ 𝒪[A.Fp] := by
        rw [hH]; exact mul_mem sg.q.2 hu
      have h2 : (sg.e (H ((sg.q : A.Fp) * u, (sg.q : A.Fp) * v))).2 ∈ 𝒪[A.Fp] := by
        rw [hH]; exact mul_mem sg.q.2 hv
      refine mem_ordR sg h1 h2 ?_
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨⟨u, hu⟩ - ⟨v, hv⟩, Subtype.ext ?_⟩
      simp only [hH, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      ring
    · intro x hx
      obtain ⟨h1, h2⟩ := ordR_sub sg hx
      exact ⟨sg.e x, ⟨h1, h2⟩, hH' x⟩
end PI.LocHaarRRW
