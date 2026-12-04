-- Prove2me | solution 1 for GlobalTheory.SplitLinear.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:32:13.27424+00:00
-- url     : https://prove2.me/submissions/8a2fbfef-f6a4-4a88-98be-a7a06a38f13f

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
namespace GlobalTheory.SplitLinear
theorem _root_.solution {G : Type} [AddCommGroup G] (A B : AddSubgroup G) [Finite (B ⧸ A.addSubgroupOf B)] :
    ∃ R : Finset G, R.card = A.relIndex B ∧ (∀ u ∈ R, u ∈ B) ∧ ∀ w ∈ B, ∃! v, v ∈ R ∧ w - v ∈ A := by
  classical
  letI := Fintype.ofFinite (B ⧸ A.addSubgroupOf B)
  have key : ∀ (w : B) (q : B ⧸ A.addSubgroupOf B), (w : G) - (q.out : B) ∈ A ↔ q = QuotientAddGroup.mk w := fun w q => by
    conv_rhs => rw [← q.out_eq', QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add_eq_sub]
  refine ⟨Finset.univ.image fun q : B ⧸ A.addSubgroupOf B => ((q.out : B) : G), ?_, fun u hu => ?_, fun w hw => ?_⟩
  · refine (Finset.card_image_of_injective _ fun _ _ h => Quotient.out_injective (Subtype.ext h)).trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hu
    exact q.out.2
  · refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientAddGroup.mk ⟨w, hw⟩)), (key ⟨w, hw⟩ _).2 rfl⟩, ?_⟩
    rintro _ ⟨hu, h⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hu
    rw [(key ⟨w, hw⟩ q).1 h]
end GlobalTheory.SplitLinear
