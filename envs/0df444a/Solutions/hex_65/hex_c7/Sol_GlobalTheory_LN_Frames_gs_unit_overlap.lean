-- Prove2me | solution 1 for GlobalTheory.LN.Frames.gs_unit_overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:09:06.418395+00:00
-- url     : https://prove2.me/submissions/9ee80bcf-e79b-48aa-ade5-0fe1309c996d

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_LN_Frames_snd_hom
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution (i j : A.ι) (a : Γ(Z, A.U i ⊓ A.U j)ˣ) (y : ((Over.mk (A.U i ⊓ A.U j).ι) ⊗ G).left) :
    gs (fst (Over.mk (A.U i ⊓ A.U j).ι) G).left y ⊤ ((A.U i ⊓ A.U j).topIso.inv.hom a.val) =
      (gm (𝟙 _ ≫ (snd (Over.mk (A.U i ⊓ A.U j).ι) G).left ≫ G.hom) y _ a).val := by
  have hm : ∀ t : (A.U i ⊓ A.U j).toScheme, (A.U i ⊓ A.U j).ι t ∈ A.U i ⊓ A.U j := fun t => t.2
  rw [Category.id_comp, snd_hom, ← gs_unit _ y _ (hm _), ← gs_pull _ (Over.mk (A.U i ⊓ A.U j).ι).hom y _ (hm _)]
  refine Eq.trans ?_ (gs_res (fst (Over.mk (A.U i ⊓ A.U j).ι) G).left y
    (show ⊤ ≤ (A.U i ⊓ A.U j).ι ⁻¹ᵁ (A.U i ⊓ A.U j) from fun t _ => hm t) trivial _)
  refine congrArg (gs _ y ⊤) ?_
  have e : (A.U i ⊓ A.U j).topIso.inv = (A.U i ⊓ A.U j).ι.appLE (A.U i ⊓ A.U j) ⊤ (fun t _ => hm t) := by
    exact (Scheme.Opens.ι_appLE (A.U i ⊓ A.U j) (A.U i ⊓ A.U j) ⊤ (fun t _ => hm t)).symm
  rw [e]; rfl
end GlobalTheory.LN.Frames
