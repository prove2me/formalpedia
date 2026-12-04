-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.exists_fn_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:33.227082+00:00
-- url     : https://prove2.me/submissions/819f4c10-21de-4b8b-ac91-932025762b5a

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_48.hex_48.Thm_GlobalTheory_FormalGeneric_appTop_spec
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_FormalGeneric_inv_bijective
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
variable {B : Type} [CommRing B] (J : Ideal B)
namespace GlobalTheory.FormalGeneric
theorem _root_.solution [IsAdicComplete J B] (a : ∀ e : ℕ, Γ(Spec (CommRingCat.of (B ⧸ J ^ (e + 1))), ⊤))
    (h : ∀ e, (adicLevelMap J (Nat.le_succ (e + 1))).appTop.hom (a (e + 1)) = a e) :
    ∃ A : Γ(Spec (CommRingCat.of B), ⊤), ∀ e, (adicLevelι J (e + 1)).appTop.hom A = a e := by
  choose b hb using fun e => (inv_bijective (B ⧸ J ^ (e + 1))).2 (a e)
  have ha : StrictMono fun n : ℕ => n + 1 := strictMono_id.add_const 1
  let φ : ∀ e : ℕ, Polynomial ℤ →+* B ⧸ J ^ (e + 1) := fun e => Polynomial.eval₂RingHom (Int.castRingHom _) (b e)
  have hφ : ∀ e, φ e Polynomial.X = b e := fun e => Polynomial.eval₂_X _ _
  have hc : ∀ {m : ℕ}, (Ideal.Quotient.factorPow J (ha.monotone m.le_succ)).comp (φ (m + 1)) = φ m := by
    intro m
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    rw [RingHom.comp_apply, hφ, hφ]
    have := h m
    rw [← hb, ← hb, appTop_spec] at this
    exact (inv_bijective _).1 this
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
    (IsAdicComplete.StrictMono.liftRingHom J ha φ hc Polynomial.X), fun e => ?_⟩
  rw [appTop_spec, ← hb, ← hφ]
  exact congrArg _ (congrArg (fun q => q Polynomial.X)
    (IsAdicComplete.StrictMono.mk_comp_liftRingHom J ha φ hc (n := e)))
end GlobalTheory.FormalGeneric
