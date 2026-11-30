-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.span_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:09.073201+00:00
-- url     : https://prove2.me/submissions/c036bf08-02bc-4f04-9572-e757860fbc3a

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
import Theorems.hex_af.hex_cd.Thm_GlobalTheory_ZH_TestMap_basis_mem_O
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_ZH_RatModel_O_le_of_specializes
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ZH_RatModel_gPt_specializes
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_fc.hex_93.Thm_GlobalTheory_ZH_RatModel_val_gPt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
variable {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution (hE : S.IsEE M U₀ EE) (l : Q.Λ) {p : ℕ} [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z)
    (hz : (gPt p ≫ y) (IsLocalRing.closedPoint _) ∈ U₀) (hl : y (cPt p) ∈ Q.W l) :
    Submodule.span (OO p) ((fun (v : S.J → Ω) j => M.val (gPt p ≫ y) (v j)) '' (EE.E (y (cPt p)))) =
      Submodule.span (OO p) (Set.range ((Q.B l).map (M.val (gPt p ≫ y)))) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hs := RatModel.gPt_specializes (y := y) rfl (IsLocalRing.closedPoint _)
    have hr := RatModel.range_eq_singleton (gPt p ≫ y) (IsLocalRing.closedPoint _)
    generalize (gPt p ≫ y) (IsLocalRing.closedPoint _) = z at hz hs hr
    rw [Q.basis l _ hl] at hv
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun i => RatModel.valLoc y _ specializes_rfl (a i), funext fun j => ?_⟩
    let BO : S.J → M.O z := fun i => ⟨Q.B l i j, basis_mem_O Q hE l hz (hs.mem_open (Q.W l).isOpen hl) i j⟩
    let aO : S.J → M.O z := fun i => ⟨a i, RatModel.O_le_of_specializes hs (a i).2⟩
    have e : (∑ i, a i • Q.B l i) j = ((∑ i, aO i * BO i : M.O z) : Ω) := by
      simp [aO, BO, Finset.sum_apply, Subalgebra.smul_def]
    beta_reduce
    rw [e, ← RatModel.valHom_apply _ z hr, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, RatModel.valHom_apply, RatModel.valHom_apply]
    exact congrArg (· * _) (RatModel.val_gPt rfl (a i)).symm
  · rintro _ ⟨i, rfl⟩
    exact ⟨Q.B l i, (Q.basis l _ hl).ge (Submodule.subset_span ⟨i, rfl⟩), rfl⟩
end GlobalTheory.ZH.TestMap
