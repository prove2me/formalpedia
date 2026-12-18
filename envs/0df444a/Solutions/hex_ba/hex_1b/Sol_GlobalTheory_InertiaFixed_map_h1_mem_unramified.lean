-- Prove2me | solution 1 for GlobalTheory.InertiaFixed.map_h1_mem_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:03:18.560239+00:00
-- url     : https://prove2.me/submissions/d08a9cdc-8c2d-4742-ac00-8aa1a867d830

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariantsStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_79.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardKerMulCardEq
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductFixedSubmoduleRestrictDual
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixed
open ReciprocityTheory.Gal
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {D : Type} [Group D] [TopologicalSpace D]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (ρ : Representation R D M) (J : Subgroup D)
variable [hJ : J.Normal]
namespace GlobalTheory.InertiaFixed
theorem _root_.solution {M' : Type} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
    [DiscreteTopology M'] (ρ' : Representation R D M') (u : M →ₗ[R] M')
    (he : ∀ g m, u (ρ g m) = ρ' g (u m)) (x : H1 ρ) (hx : x ∈ H1ur ρ J) :
    mapH1 ρ ρ' u continuous_of_discreteTopology he x ∈ H1ur ρ' J := by
  induction x using Submodule.Quotient.induction_on with | H f =>
  rw [H1ur, LinearMap.mem_ker] at hx ⊢
  change Submodule.Quotient.mk (restrictCocycles1 ρ J.subtype continuous_subtype_val f) = 0 at hx
  change Submodule.Quotient.mk (restrictCocycles1 ρ' J.subtype continuous_subtype_val
    (cocycles1MapOfEquivariant ρ ρ' u continuous_of_discreteTopology he f)) = 0
  rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
  obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hx
  refine (mem_coboundaries1 _ _).2 ⟨u m, fun σ => ?_⟩
  have e := hm σ
  change f.1 σ = ρ σ m - m at e
  change u (f.1 σ) = ρ' σ (u m) - u m
  rw [e, map_sub, he]
end GlobalTheory.InertiaFixed
