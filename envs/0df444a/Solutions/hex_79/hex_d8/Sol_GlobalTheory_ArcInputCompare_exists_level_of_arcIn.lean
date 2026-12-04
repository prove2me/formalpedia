-- Prove2me | solution 1 for GlobalTheory.ArcInputCompare.exists_level_of_arcIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:40.760896+00:00
-- url     : https://prove2.me/submissions/ed214d90-761e-42c6-9b68-1b3bffdf4a9e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Theorems.hex_2d.hex_18.Thm_GlobalTheory_ArcInputCompare_exists_level
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_64.hex_34.Thm_GlobalTheory_DegActCompare_forall_qkExt_iff
import Theorems.hex_ff.hex_b9.Thm_GlobalTheory_DegActCompare_qkExt_iff
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_IsFracImage_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcInputCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
namespace GlobalTheory.ArcInputCompare
theorem _root_.solution (a : ArcIn D l β O' b) (gam : c.F →+* FractionRing O')
    (hg : ∀ x, gam (β x) = algebraMap O' (FractionRing O') (b x)) (r z : O) (hr : ((β r : c.F) : ℂ) = H.rt0)
    (hz : ((β z : c.F) : ℂ) = zeta l.A) :
    TateUniformizationInput.GtDetCond D a.oa (AlgebraicClosure (FractionRing O'))
      (algebraMap (FractionRing O') _ (gam (TateUniformizationInput.coeffRt c))) ∧
    ∃ lv : TateUniformizationInput.QLevel D l a.oa (FractionRing O'), lv.etaA = a.etaA ∧ (∀ v ∈ halfLat D l, lv.eta v = a.eta v) ∧
      ∃ J : TateUniformizationInput.QTateIso D a.oa (AlgebraicClosure (FractionRing O')),
        J.Induces lv (Algebra.ofId (FractionRing O') _) (algebraMap (FractionRing O') _ (gam (TateUniformizationInput.coeffZeta c))) := by
  have : CharZero (FractionRing O') := (gam.charZero_iff gam.injective).1 inferInstance
  have hB := a.bimult
  obtain ⟨h₁, I, hζ, hA, hM⟩ := a.geom (AlgebraicClosure (FractionRing O')) r z hr hz _ rfl
  have er : TateUniformizationInput.coeffRt c = β r := Subtype.ext hr.symm
  have ez : TateUniformizationInput.coeffZeta c = β z := Subtype.ext hz.symm
  have h₀ : (algebraMap (FractionRing O') (AlgebraicClosure (FractionRing O'))).comp
    (algebraMap (FractionRing O') (FractionRing O')) = algebraMap _ _ := RingHom.ext fun _ => rfl
  rw [er, ez, hg, hg]
  refine ⟨(det_iff _).1 h₁, ?_⟩
  obtain ⟨lv, e₁, e₂⟩ := exists_level hB _ h₀ I a.eta a.etaA
    (fun v => hA v _ ((TorusExt.qkExt_iff hB _ h₀ _ _).2 rfl))
    (fun v hv => hM v hv _ ((TorusExt.qkExt_iff hB _ h₀ _ _).2 rfl))
  refine ⟨lv, e₁, e₂, toQTateIso hB I, hζ, fun v => ?_, fun v hv => ?_⟩
  · rw [e₁]; exact (DegActCompare.forall_qkExt_iff hB _ _ _).1 (hA v)
  · rw [e₂ v hv]; exact (DegActCompare.forall_qkExt_iff hB _ _ _).1 (hM v hv)
end GlobalTheory.ArcInputCompare
