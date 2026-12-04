-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.exists_theta_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:41.407715+00:00
-- url     : https://prove2.me/submissions/047317c4-716a-48c5-8fae-814fe3906c0d

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}
variable {F : Type} [Field F] {t : Sp F ⟶ S}
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (θ : ThetaGrp A L k (Over.mk t)) {c : F} (hc : c ≠ 0) :
    ∃ θ' : ThetaGrp A L k (Over.mk t), θ'.pt = θ.pt ∧
      ∀ s s' : SecOver (R := F) (fst (Over.mk t) A).left (LPow A L k (Over.mk t)), ActVal θ s s' →
        ActVal θ' s (c • s' : SecOver (R := F) (fst (Over.mk t) A).left (LPow A L k (Over.mk t))) := by
  let u : Γ((Over.mk t ⊗ A).left, ⊤)ˣ :=
    ((Ne.isUnit hc).map (constHom (R := F) (fst (Over.mk t) A).left ⊤)).unit
  refine ⟨⟨θ.pt, scaleGen u θ.φ, scaleGen_isGen u θ.φ θ.isGen⟩, rfl, fun s s' h Z r z J hJ => ?_⟩
  have e₁ : (gm r z ⊤ u).val = constVal (R := F) (r ≫ (fst (Over.mk t) A).left) z c :=
    (gs_unit r z ⊤ trivial u).symm.trans (gs_const _ r z ⊤ trivial c)
  have e₂ : thetaVal ⟨θ.pt, scaleGen u θ.φ, scaleGen_isGen u θ.φ θ.isGen⟩ r z J = gm r z ⊤ u * thetaVal θ r z J :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z le_top
      (hJ.mem ![(snd (Over.mk t) A).left, (translPt A θ.pt).left] r) u) rfl)
  refine (sval_smul' (K := Fin 1) (φ := fun _ => (snd (Over.mk t) A).left) (ε := fun _ => k) hJ r c s').trans ?_
  rw [e₂, Units.val_mul, e₁, _root_.mul_assoc]
  exact congrArg _ (h Z r z J hJ)
end GlobalTheory.ThetaTranslate
