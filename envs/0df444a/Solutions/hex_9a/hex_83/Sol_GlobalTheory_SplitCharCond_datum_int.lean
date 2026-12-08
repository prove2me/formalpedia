-- Prove2me | solution 1 for GlobalTheory.SplitCharCond.datum_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:06:26.55266+00:00
-- url     : https://prove2.me/submissions/5fc22d65-00f3-4f5c-8f3d-21e227a892b2

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Theorems.hex_9c.hex_9d.Thm_GlobalTheory_SplitCharCond_conj_int
import Theorems.hex_d3.hex_96.Thm_GlobalTheory_SplitCharCond_pr_int
import Theorems.hex_5f.hex_ab.Thm_GlobalTheory_SplitCharCond_exists_idem
import Theorems.hex_67.hex_45.Thm_GlobalTheory_SplitCharCond_pr_pair_tmul
import Theorems.hex_2e.hex_a1.Thm_GlobalTheory_SplitCharCond_xi_zero_projection_integral
import Theorems.hex_cc.hex_d9.Thm_GlobalTheory_SplitCharCond_AA_tmul_int
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCharCond
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
namespace GlobalTheory.SplitCharCond
theorem _root_.solution (hU : p.UnitAA) {z : D.host.E} (hz : z ∈
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0 * D.host.AA * D.host.AAbar) :
    p.pr (incA D z) ∈ 𝒪[k] := by
  obtain ⟨η, hη, h0, h⟩ := exists_idem p
  refine FractionalIdeal.mul_induction_on (C := fun z => p.pr (incA D z) ∈ 𝒪[k]) hz (fun u hu b hb => ?_)
    (fun u w hu hw => by rw [map_add, map_add]; exact add_mem hu hw)
  rw [map_mul, map_mul]
  refine mul_mem ?_ ?_
  · refine FractionalIdeal.mul_induction_on (C := fun z => p.pr (incA D z) ∈ 𝒪[k]) hu (fun s hs a ha => ?_)
      (fun u w hu hw => by rw [map_add, map_add]; exact add_mem hu hw)
    rw [map_mul, map_mul]
    refine mul_mem ?_ ?_
    · obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs
      rw [Algebra.smul_def, map_mul, map_mul]
      refine mul_mem ?_ (xi_zero_projection_integral p hU)
      rw [← pr_pair_tmul p h]
      exact pr_int p (AddSubgroup.subset_closure ⟨η, hη, r, rfl⟩)
    · rw [← pr_pair_tmul p h]
      exact pr_int p (AA_tmul_int p hU hη h0 ha)
  · rw [← pr_pair_tmul p h]
    have h1 := conj_int (AA_tmul_int p hU hη h0 (Formalism.L2.Pj.conj_mem_AA D hb))
    change η ⊗ₜ[D.host.F] star (D.host.conj b) ∈ intAE D at h1
    rw [bridge_star_holds D.R D.host, Formalism.L2.Pj.conj_conj] at h1
    exact pr_int p h1
end GlobalTheory.SplitCharCond
