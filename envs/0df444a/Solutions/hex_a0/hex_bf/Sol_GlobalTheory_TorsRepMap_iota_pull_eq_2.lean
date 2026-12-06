-- Prove2me | solution 2 for GlobalTheory.TorsRepMap.iota_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:42.307883+00:00
-- url     : https://prove2.me/submissions/4b9b79e2-c921-4ae6-a3d4-cfca2c1587f1

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCoverStatement
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionToG
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtOfIsFinite
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
import Definitions.hex_aa.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartImageGenericStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullbackStatement
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtaleStatement
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImage
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_CoordAdd_pt_ext
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_GeneratorLaw_pt_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsRepMap
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorsionFormCompare GlobalTheory.TorusModel GlobalTheory.FieldRestrictionTest
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {Gt : Over (Sp R)} [GrpObj Gt] {Φ : ∀ T, (T ⟶ Gt) ≃ GtPt D T}
namespace GlobalTheory.TorsRepMap
theorem _root_.solution {W : (Sp R).Opens} {ψW : PsiOn D W} {T T' : Over W.toScheme} (h₁ h₂ : T' ⟶ T) {y : D.X}
    {g : GtPt D (overW W T)} (hg : GtPt.IsIotaW ψW y g) {g₁ g₂ : GtPt D (overW W T')}
    (H₁ : GtPt.IsPull ((Over.map W.ι).map h₁).left g g₁) (H₂ : GtPt.IsPull ((Over.map W.ι).map h₂).left g g₂) :
    g₁ = g₂ := by
  have key : ∀ (h : T' ⟶ T) (g' : GtPt D (overW W T')), GtPt.IsPull ((Over.map W.ι).map h).left g g' →
      g'.b = DegPre.cT D _ y ∧ ∀ χ z J, Good D.P.L z J →
        val (g'.s χ) (𝟙 _) z J = val (ψW.tau y χ) T'.hom z J := fun h g' H => by
    refine ⟨?_, fun χ z J hJ => ?_⟩
    · have : g'.b = (Over.map W.ι).map h ≫ g.b := Over.OverMorphism.ext H.1
      rw [this, hg.1, DegPre.cT, comp_toUnit_assoc]
    · refine (val_corr hJ (H.2 χ) _).trans ((val_pull hJ _ _ _).trans ((val_corr hJ (hg.2 χ) _).trans
        ((val_pull hJ _ _ _).trans ?_)))
      rw [Category.id_comp]
      exact congrArg (fun m => val (ψW.tau y χ) m z J) (Over.w h)
  obtain ⟨a₁, b₁⟩ := key h₁ g₁ H₁
  obtain ⟨a₂, b₂⟩ := key h₂ g₂ H₂
  exact pt_ext (a₁.trans a₂.symm) fun χ z J hJ => (b₁ χ z J hJ).trans (b₂ χ z J hJ).symm
end GlobalTheory.TorsRepMap
