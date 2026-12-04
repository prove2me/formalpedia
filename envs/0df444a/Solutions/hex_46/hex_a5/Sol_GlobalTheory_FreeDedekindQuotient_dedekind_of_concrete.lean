-- Prove2me | solution 1 for GlobalTheory.FreeDedekindQuotient.dedekind_of_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:38:48.704623+00:00
-- url     : https://prove2.me/submissions/0efed589-60d3-47d3-928e-cc1b3b0dbc22

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_75.Thm_Formalism_MainNotions_DIV_Inh_OsRingOfIntegers_of_concrete
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FreeDedekindQuotient
open Formalism.BasicNotions NumberField
namespace GlobalTheory.FreeDedekindQuotient
theorem _root_.solution (D : D7) (h : Function.Injective D.what₂.OtoLL ∧
    ∃ F : Subfield D.what₂.LL, ∀ x, x ∈ D.what₂.OtoLL.range ↔ x ∈ F ∧ IsIntegral ℤ x) :
    IsDedekindDomain D.what₂.O := by
  obtain ⟨hinj, F, hF⟩ := h
  have hc : Formalism.MainNotions.DIV.Inh.OsConcrete D := by
    refine ⟨hinj, F.toIntermediateField (fun x => by
      rw [eq_ratCast (algebraMap ℚ D.what₂.LL) x]; exact SubfieldClass.ratCast_mem F x), ?_⟩
    ext x
    have := hF x
    rw [RingHom.mem_range] at this
    exact this
  obtain ⟨K, _, _, ⟨e⟩⟩ := Formalism.MainNotions.DIV.Inh.OsRingOfIntegers_of_concrete D hc
  exact { e.symm.toMulEquiv.isDomain _, isNoetherianRing_of_ringEquiv _ e, Ring.DimensionLEOne.of_ringEquiv e.symm,
      IsIntegrallyClosed.of_equiv e with }
end GlobalTheory.FreeDedekindQuotient
