-- Prove2me | solution 1 for GlobalTheory.Mum.exists_secs_finExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:05:40.515486+00:00
-- url     : https://prove2.me/submissions/08b9daae-4c6b-4a91-8b8e-ac2567947364

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_d0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecsOfIntFam
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLeadValue
import Definitions.hex_53.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjectiveStatement
import Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaFamilyPrescribedLeadingTermStatement
import Definitions.hex_20.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullOfSval
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSmoothAffineSurjectiveFourierTerms
import Definitions.hex_e1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermNonzeroClosed
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullDegIdentitySelfAdmissible
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ae.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsPrescribedReductionFiniteExt
import Theorems.hex_45.hex_53.Thm_GlobalTheory_Mum_SecsAsm_secs_exists
import Theorems.hex_76.hex_e4.Thm_GlobalTheory_DegPullId_exists_isPullDeg_id_self
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (C : LabCover D), ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsLocalRing R₁) (ρ : R →+* R₁) (D₁ : DegData R₁ (maximalIdeal R₁)) (C₁ : LabCover D₁), FinExt ρ ∧ Nonempty (IsPullDeg ρ D.toPre D₁.toPre) ∧ Nonempty (Secs C₁.toModif C₁.G C₁.P.L.L C₁.α) := by
  intro R _ _ _ hB D C
  obtain ⟨h, -, -⟩ := GlobalTheory.DegPullId.exists_isPullDeg_id_self R (maximalIdeal R) hB.1 D
  exact ⟨R, inferInstance, inferInstance, inferInstance, RingHom.id R, D, C,
    ⟨hB.1, Function.injective_id, RingHom.Finite.id R⟩, ⟨h⟩, GlobalTheory.Mum.SecsAsm.secs_exists R hB D C⟩
end GlobalTheory.Mum
