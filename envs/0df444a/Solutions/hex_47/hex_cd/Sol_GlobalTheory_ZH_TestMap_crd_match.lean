-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.crd_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:06.513688+00:00
-- url     : https://prove2.me/submissions/5f5ffedf-4127-4d54-938a-123f130ef2a6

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
import Theorems.hex_92.hex_10.Thm_GlobalTheory_ZH_TestMap_crd_comb
import Theorems.hex_aa.hex_7b.Thm_GlobalTheory_ZH_TestMap_toG_over
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_ZH_TestMap_exists_real_crd
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_c2.hex_ea.Thm_GlobalTheory_ZH_TestMap_val_c_mul
import Theorems.hex_cf.hex_52.Thm_GlobalTheory_ZH_TestMap_gPt_mem
import Theorems.hex_58.hex_98.Thm_GlobalTheory_ZH_TestMap_ptA_fst
import Theorems.hex_01.hex_f4.Thm_GlobalTheory_ZH_TestMap_ptA_over
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_ZH_CrdCalc_crd_smul
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_ZH_CrdCalc_crd_unique
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ZH_RatModel_gPt_specializes
import Theorems.hex_35.hex_92.Thm_GlobalTheory_ZH_ThetaSys_Real_immBy_basis
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
variable {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} {Q : Clos ρ M U₀ EE}
  {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} {t : ρ.GeoTest p y₀}
  (c : Q.Fac y t.u)
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution [ArithBase o Ω] (hL : GlobalTheory.UT.LL) (hE : S.IsEE M U₀ EE) {l : Q.Λ} (hl : y (cPt p) ∈ Q.W l)
    {m : Matrix S.J S.J t.u.V} (hm : (Q.B l).map (M.val (gPt p ≫ y)) =
      (m.map fun a => (t.u.j a : PadicAlgCl p)) * t.b.map (algebraMap _ (PadicAlgCl p)))
    (a : t.u.PtC) (x : Sp (PadicAlgCl p) ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme)
    (hx : x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι = ptA c a ≫ Q.a₀) :
    ∃ v, Crd (t.u.H S.N) (fun i => comb t.u.G.hom t.σ (m i)) (t.u.toG a) v ∧
      Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x v := by
  obtain ⟨v, -, hv⟩ := exists_real_crd (GlobalTheory.ZH.ThetaSys.Real.immBy_basis hL o Ω S ρ) (t.u.toA a)
  obtain ⟨w, hw⟩ := CrdCalc.crd_exists (pull_isLB Q.isLB (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x
  have h1 := Q.rel l _ x w hw
  rw [← Category.assoc, hx, ptA_over] at h1
  have h2 := Q.crd _ (ptA c a) v (by rw [ptA_fst]; exact hv)
  obtain ⟨e, he⟩ := CrdCalc.crd_unique h2 h1
  have h3 := crd_comb m ((toG_over t.u a).trans (spMap_comp _ _).symm) (t.link a v hv)
  refine ⟨w, ?_, hw⟩
  have h4 := mul_eq_one_comm.1 (val_c_mul Q hE l (gPt p ≫ y) (gPt_mem c _)
    ((RatModel.gPt_specializes (y := y) rfl _).mem_open (Q.W l).isOpen hl))
  have h5 : ((Q.c l).map (valR (gPt p ≫ y) (Q.W l))).mulVec w = (e : PadicAlgCl p) • v := funext he
  have h6 : w = (e : PadicAlgCl p) • ((Q.B l).map (M.val (gPt p ≫ y))).mulVec v := by
    rw [← Matrix.mulVec_smul, ← h5, Matrix.mulVec_mulVec, h4, Matrix.one_mulVec]
  rw [h6, hm, ← Matrix.mulVec_mulVec]
  exact CrdCalc.crd_smul e h3
end GlobalTheory.ZH.TestMap
