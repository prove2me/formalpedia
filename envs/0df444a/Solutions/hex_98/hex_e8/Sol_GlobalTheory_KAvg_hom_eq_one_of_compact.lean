-- Prove2me | solution 1 for GlobalTheory.KAvg.hom_eq_one_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:58:42.171678+00:00
-- url     : https://prove2.me/submissions/6a1b0299-4b8f-47f4-94ac-e0f12574a33e

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_39.hex_da.Thm_GlobalTheory_LeviCols_key
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KAvg
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.KAvg
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (L : Subgroup G) (hL : IsCompact (L : Set G))
    (φ : G →* ℝ≥0) (hφ : Continuous φ) {l : G} (hl : l ∈ L) : φ l = 1 := by
  obtain ⟨C, hC⟩ := (hL.image hφ).bddAbove
  have key : ∀ m ∈ L, φ m ≤ 1 := fun m hm => by
    by_contra h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    exact not_le.2 hk (by rw [← map_pow]; exact hC ⟨_, pow_mem hm k, rfl⟩)
  refine le_antisymm (key l hl) ?_
  have h1 := key _ (inv_mem hl)
  calc (1 : ℝ≥0) = φ l * φ l⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ φ l * 1 := by gcongr
    _ = _ := mul_one _
end GlobalTheory.KAvg
