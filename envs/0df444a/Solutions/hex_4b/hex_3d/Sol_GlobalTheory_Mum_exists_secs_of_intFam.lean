-- Prove2me | solution 1 for GlobalTheory.Mum.exists_secs_of_intFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:45:23.834481+00:00
-- url     : https://prove2.me/submissions/f5db1149-a650-4265-80ae-8af00d6573cc

import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_61.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailRest
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapThetaExpansionAllTraitsStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOriginNormalisationUnitAtTraitsStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSectionNormalisedUnitAtTraitsStatement
import Definitions.hex_d0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecsOfIntFam
import Theorems.hex_16.hex_3e.Thm_GlobalTheory_Mum_SecsDesc_assemble
import Theorems.hex_20.hex_71.Thm_GlobalTheory_T_exists_map_thetaExpansion_all_traits
import Theorems.hex_75.hex_7c.Thm_GlobalTheory_T_exists_origin_normalisation_unit_at_traits
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_T_exists_thetaSection_normalised_unit_at_traits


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
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (C : LabCover D), (∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ Φ : IntFam (maximalIdeal R) D.toPre (C.n ^ j) → SecK C.P.L.L C.α (C.n ^ j), ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ u : Wˣ, ∀ F, T.Exp 1 u (Φ F) F) ∧ ∀ F₁ : IntFam (maximalIdeal R) D.toPre 1, ∃ θ : SecK C.P.L.L C.α 1, ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ u : Wˣ, T.Exp 1 u θ F₁ :=
  GlobalTheory.Mum.SecsDesc.assemble GlobalTheory.T.exists_map_thetaExpansion_all_traits GlobalTheory.T.exists_origin_normalisation_unit_at_traits GlobalTheory.T.exists_thetaSection_normalised_unit_at_traits
end GlobalTheory.Mum
