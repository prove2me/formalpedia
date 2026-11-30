-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.differentiableAt_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:22.881081+00:00
-- url     : https://prove2.me/submissions/a011595e-409e-4941-b373-ec492bd6afe9

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_4a.hex_0f.Thm_GlobalTheory_HolLieFrame_differentiableAt_fderiv
import Theorems.hex_3b.hex_10.Thm_GlobalTheory_HolLieFrame_differentiableAt_of_forms
import Theorems.hex_31.hex_cf.Thm_GlobalTheory_HolLieFrame_exists_hol_snd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3e.hex_eb.Thm_GlobalTheory_LocalLift_isDerivAt0_const
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin
namespace GlobalTheory.ThetaValueCont
theorem _root_.solution {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g m : ℕ}
    {B : Set (Fin m → ℂ)} {b₀ : Fin m → ℂ} (hB : B ∈ 𝓝 b₀) (ev : (Fin m → ℂ) → (R →+* ℂ))
    (hev : ∀ c, DifferentiableAt ℂ (fun b => ev b c) b₀) {e : ∀ b, (Fin g → ℂ) → (Over.mk (spMap (ev b)) ⟶ G)}
    (hol : IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => (e bz.1 bz.2).left))
    (he : IsExp (spMap (ev b₀)) (e b₀)) (ψ : Sp (DualNumber R) ⟶ G.left) {W : (Fin m → ℂ) → Fin g → ℂ}
    (hW : ∀ b ∈ B, IsDerivAt0 (fun z => (e b z).left) (W b) (spMap (Chart.dualMapR (ev b)) ≫ ψ)) :
    DifferentiableAt ℂ W b₀ := by
  have hb₀ := mem_of_mem_nhds hB
  refine HolLieFrame.differentiableAt_of_forms _ b₀ fun w hw => ?_
  have hw' : ∀ (O : G.left.Opens) (f : Γ(G.left, O)), ⊤ ≤ (e b₀ 0).left ⁻¹ᵁ O →
      fderiv ℂ (fun z => valAt' (e b₀ z).left O f) 0 w = 0 := by
    intro O f hO
    refine hw (fun b => fderiv ℂ (fun z => valAt' (e b z).left O f) 0)
      (HolLieFrame.differentiableAt_fderiv (e := fun b z => (e b z).left) hol hb₀ O f hO) ?_
    obtain ⟨F, hF, hF'⟩ := HolLieFrame.exists_hol_snd ψ ev b₀ hev O f
      ((top_le_preimage_iff _ O).2 (by rw [(hW b₀ hb₀).1]; exact hO))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [hF', hB] with b ⟨h, e⟩ hb
    exact ((hW b hb).2 O h f).symm.trans e
  have d₁ := LocalLift.isDerivAt0_const (fun z => (e b₀ z).left) w hw'
  have d₀ := LocalLift.isDerivAt0_const (fun z => (e b₀ z).left) 0 fun _ _ _ => map_zero _
  let v₀ : epsPt (spMap (ev b₀)) ⟶ G :=
    Over.homMk (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ (e b₀ 0).left)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (e b₀ 0))))
  exact (he.2.2.2.2 v₀ d₁.1).unique d₁ d₀
end GlobalTheory.ThetaValueCont
