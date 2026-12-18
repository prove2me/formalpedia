-- Prove2me | solution 1 for GlobalTheory.Mum.has_of_galois_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:50:48.275571+00:00
-- url     : https://prove2.me/submissions/f91d95d4-2b96-429a-aac7-2cf8635f2a4b

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibre
import Definitions.hex_16.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOfGalAct
import Definitions.hex_cf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNearGaloisQuotient
import Definitions.hex_39.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapClosedPointOfFinite
import Definitions.hex_ad.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedSemiAbelianGaloisDescent
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_7a.hex_54.Thm_GlobalTheory_Mum_comp_eq_of_near
import Theorems.hex_67.hex_ea.Thm_GlobalTheory_Mum_descend_of_near
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Mum_exists_near_galois_quotient
import Theorems.hex_90.hex_24.Thm_GlobalTheory_Mum_has_of_galAct
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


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
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), Base R → FinExt ρ → IsGal ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G'), GalAct ρ hD U' → Has D := by
  intro R R' _ _ _ _ _ _ ρ hB hF hG D D' hD A' G' _ _ hG' U' a
  obtain ⟨N, hL, hinv⟩ := exists_near_galois_quotient R hB R' ρ hF hG D D' hD A' G' hG' U' a
  have hP : IsProper (spMap ρ) := by
    have : IsFinite (spMap ρ) := (IsFinite.SpecMap_iff _).2 hF.2.2
    infer_instance
  have hS : Surjective (spMap ρ) := ⟨hF.2.2.to_isIntegral.comap_surjective hF.2.1⟩
  obtain ⟨G, _, _, β, i, hGs, hpb, -, hu⟩ :=
    descend_of_near R hB.1 (Sp R') (spMap ρ) hP hS inferInstance G' hG' N hL
  exact has_of_galAct R hB R' ρ hF hG D D' hD A' G' hG' U' a G β hGs hpb fun σ =>
    comp_eq_of_near ρ hF.2.2 G' hG' N G hGs.separated β hpb.1.w i hu σ (a.act σ) (a.cart σ).1.w (hinv σ)
end GlobalTheory.Mum
