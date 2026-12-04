-- Prove2me | solution 1 for GlobalTheory.Orb.smoothOp_typeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:58.130772+00:00
-- url     : https://prove2.me/submissions/a73bb254-e786-45df-8f4d-0af11bfa62bb

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_5b.hex_60.Thm_GlobalTheory_Orb_isOpen_kerSet
import Theorems.hex_71.hex_ac.Thm_GlobalTheory_Orb_isCompact_kerSet
import Theorems.hex_69.hex_c5.Thm_GlobalTheory_Orb_proj_of_weak
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_12.hex_86.Thm_GlobalTheory_OpTrace_eq_of_forall_dual
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_Orb_indicator_mem_SB
import Theorems.hex_ac.hex_28.Thm_GlobalTheory_Orb_typeIdem_mem_SB
import Theorems.hex_ef.hex_8c.Thm_GlobalTheory_PRep_IsSmooth_isLocallyConstant_orbit
import Theorems.hex_1b.hex_cd.Thm_GlobalTheory_PRep_IsSmooth_map_smoothOp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
variable {r : K →* Q} (hr : Function.Surjective r) (hk : IsOpen (r.ker : Set K))
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ Q W)
include hr hk
namespace GlobalTheory.Orb
theorem _root_.solution [T2Space G] [Finite Q] (hτ : τ.IsIrreducible) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) :
    (∀ k : K, smoothOp ρ μ (typeIdem μ r τ) ∘ₗ ρ k = ρ k ∘ₗ smoothOp ρ μ (typeIdem μ r τ)) ∧
      smoothOp ρ μ (typeIdem μ r τ) ∘ₗ smoothOp ρ μ (typeIdem μ r τ) = smoothOp ρ μ (typeIdem μ r τ) ∧
      LinearMap.range (smoothOp ρ μ (typeIdem μ r τ)) = (isotypic (ρ.comp K.subtype) (τ.comp r)).toSubmodule ∧
      (smoothOp ρ μ (typeIdem μ r τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp r) (ρ.comp K.subtype), f ≠ 0) := by
  have he := typeIdem_mem_SB μ r τ ho hc hk
  have hb := indicator_mem_SB (isOpen_kerSet ho hk) (isCompact_kerSet hc hk)
  exact proj_of_weak μ ho hc hr hk τ hτ (L := univ) (fun v w h => eq_of_forall_dual fun l => h l trivial)
    (fun _ _ _ => trivial) (fun l _ v => ((hρ.isLocallyConstant_orbit v).comp l).continuous)
    (fun l _ v => hρ.map_smoothOp hb.1 hb.2 l v) fun l _ v => hρ.map_smoothOp he.1 he.2 l v
end GlobalTheory.Orb
