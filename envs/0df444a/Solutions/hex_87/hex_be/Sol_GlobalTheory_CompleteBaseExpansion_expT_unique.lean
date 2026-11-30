-- Prove2me | solution 1 for GlobalTheory.CompleteBaseExpansion.expT_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:37:31.347902+00:00
-- url     : https://prove2.me/submissions/a47d6293-3e08-4a04-8a0e-a15fa9dfe5ba

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_c1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePower
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_4b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBase
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_BaseExpansionExists_sval_zero
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_BaseExpansionExists_zero_of_sval
import Theorems.hex_3d.hex_2c.Thm_GlobalTheory_ExpUniq_eq_of_diffSec
import Theorems.hex_0a.hex_7c.Thm_GlobalTheory_ExpUniq_expT_diff
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_ExpUniq_gs_eq_zero_of_sval
import Theorems.hex_0d.hex_8b.Thm_GlobalTheory_ExpUniq_sval_diffSec
import Theorems.hex_71.hex_ea.Thm_GlobalTheory_ExpUniq_sval_term_eq_zero
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_sec_eq_zero_and_hom_eq_of_thickenings
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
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
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.CompleteBaseExpansion
open GlobalTheory.BaseExpansionExists
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegPre R} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.CompleteBaseExpansion
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ Ideal.jacobson ⊥) (U : PreU I D A G) (k : ℕ)
    (σ : U.SecGT (𝟙_ _) k) (f f' : ∀ α, SecBT D (𝟙_ _) k α) (h : U.ExpT (𝟙_ _) k σ f) (h' : U.ExpT (𝟙_ _) k σ f') :
    f = f' := by
  have hd := ExpUniq.expT_diff h h'
  have := D.P.isAb.smooth
  have := D.P.isAb.geomConnected
  have lam : (snd (𝟙_ _) D.P.A).left ≫ (λ_ D.P.A).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, ← leftUnitor_hom, Iso.hom_inv_id, Over.id_left]
  have lam' : (λ_ D.P.A).inv.left ≫ (snd (𝟙_ _) D.P.A).left = 𝟙 _ := by
    rw [← Over.comp_left, ← leftUnitor_hom, Iso.inv_hom_id, Over.id_left]
  refine funext fun α => ExpUniq.eq_of_diffSec (zero_of_sval D.P.isLB fun y J hJ => ?_)
  obtain ⟨s, hs⟩ := exists_pull (λ_ D.P.A).inv.left (fun _ => rfl) (ExpUniq.diffSec (f α) (f' α))
  have h₀ := (sec_eq_zero_and_hom_eq_of_thickenings R I hI D.P.A).1 _ (DVR.linComb_isLB _ D.P.isLB _ _) s
    fun e j => fn_ext fun z hz => by
      have hz' : (𝟙 (thickObj R I e D.P.A).left : _ ⟶ _) z ∈ (fstG I e D.P.A).left ⁻¹ᵁ _ := hz
      refine (gs_pull (𝟙 _) (fstG I e D.P.A).left z _ hz' _).trans (Eq.trans ?_ ((gs_eq (𝟙 _) z _ hz' _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))).symm)
      refine ExpUniq.gs_eq_zero_of_sval D.P.isLB s _ z (fun J hJ => (hs _ _ z J hJ).trans ?_) j hz'
      refine ExpUniq.sval_term_eq_zero hd (fun Z r z J hJ => by rw [ExpUniq.sval_diffSec _ _ _ hJ, sub_self]) α e _
        (pullback.snd D.P.A.hom (thick R I e)) ?_ z J hJ
      rw [Category.assoc _ _ (snd (𝟙_ _) D.P.A).left, lam', Category.comp_id, Category.id_comp]
      exact pullback.condition
  have E := (hs _ (snd (𝟙_ _) D.P.A).left y J hJ).symm.trans (sval_zero h₀ _ hJ)
  rwa [lam] at E
end GlobalTheory.CompleteBaseExpansion
