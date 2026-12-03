-- Prove2me | solution 1 for GlobalTheory.UT.EndBaseChange.points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:20:01.883398+00:00
-- url     : https://prove2.me/submissions/b4031a8a-14d1-4e9d-a04b-81a3162bdcdf

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Theorems.hex_30.hex_85.Thm_GlobalTheory_ArcPull_isPullGtF_iff_eq
import Theorems.hex_80.hex_6f.Thm_GlobalTheory_ArcPull_pullGt_injective
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_ArcPull_pullGt_unique
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_4a.hex_24.Thm_P2M_GlobalTheory_ArcPull_pullGt_unique__0c78e2f4f9be
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EndBaseChange
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
attribute [local instance] GlobalTheory.TorusExt.gtGroup
open GlobalTheory.TorusExt
namespace GlobalTheory.UT.EndBaseChange
theorem _root_.solution (hG : GlobalFnsSt) {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
    (hB : D.TauBimult) (hB' : D'.TauBimult) (F : Type) [Field F] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R') F] (hF : Compat φ F) :
    (∀ g, ∃! g', IsPullGtF φ hD F g g') ∧ (∀ g', ∃! g, IsPullGtF φ hD F g g') ∧
      (∀ g g' y, IsPullGtF φ hD F g g' → (GtPtF.IsIota (hD.xe y) g ↔ GtPtF.IsIota y g')) ∧
      ∀ k g g' h h', IsPullGtF φ hD F g g' → IsPullGtF φ hD F h h' →
        (GtPtF.IsNsmul k g h ↔ GtPtF.IsNsmul k g' h') := by
  have inj := pullGt_injective hD hG hF
  refine ⟨fun g => (exists_pullGt hD hG hF g).elim fun g' h => ⟨g', h, fun _ h' => pullGt_unique hD hF h' h⟩,
    fun g' => ?_, fun g g' y h => ?_, fun k g g' h h' a b => ?_⟩
  · obtain ⟨p, -, hp⟩ := qkPullExists hG R R' φ D D' hD F hF 0
      (qkMk hB' 0 g' ((zero_nsmul g').trans (map_zero _).symm))
    exact ⟨p.g, hp, fun _ h' => pullGt_unique' hD h' hp⟩
  · rw [(isPullGtF_iff_eq hD hG hF _ _).1 h, isIota_iff_eq hB, isIota_iff_eq hB', ← pullGt_iota hD hG hF hB hB',
      inj.eq_iff]
  · rw [(isPullGtF_iff_eq hD hG hF _ _).1 a, (isPullGtF_iff_eq hD hG hF _ _).1 b, isNsmul_iff_eq, isNsmul_iff_eq,
      ← map_nsmul, inj.eq_iff]
end GlobalTheory.UT.EndBaseChange
