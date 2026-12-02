-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.crd_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:04.290889+00:00
-- url     : https://prove2.me/submissions/8f2c36d1-0ae8-46f8-a24f-235526b9fe98

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_c2.hex_79.Thm_GlobalTheory_ZH_TestMap_exists_ptC
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_ZH_TestMap_exists_real_crd
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_35.hex_92.Thm_GlobalTheory_ZH_ThetaSys_Real_immBy_basis
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (t : ρ.GeoTest p y₀)
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution [ArithBase o Ω] (hL : GlobalTheory.UT.LL) (hb : t.b.det ≠ 0) (a : Sp (PadicAlgCl p) ⟶ t.u.G.left)
    (ha : a ≫ t.u.G.hom = spMap ((OO p).subtype.comp t.u.j)) : ∃ w, w ≠ 0 ∧ Crd (t.u.H S.N) t.σ a w := by
  obtain ⟨a', h⟩ := exists_ptC t.u a (ha.trans (spMap_comp _ _))
  obtain ⟨v, hv, hc⟩ := exists_real_crd (GlobalTheory.ZH.ThetaSys.Real.immBy_basis hL o Ω S ρ) (t.u.toA a')
  have hd : (t.b.map (algebraMap _ (PadicAlgCl p))).det ≠ 0 := by
    have := (map_ne_zero (algebraMap _ (PadicAlgCl p))).2 hb
    rwa [RingHom.map_det] at this
  have h1 := t.link a' v hc
  rw [h] at h1
  exact ⟨_, fun h0 => hv (Matrix.eq_zero_of_mulVec_eq_zero hd h0), h1⟩
end GlobalTheory.ZH.TestMap
