-- Prove2me | solution 1 for GlobalTheory.SpecTangent.exists_sec_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:42.864349+00:00
-- url     : https://prove2.me/submissions/f2407efa-d9ae-474c-b4dc-d53c1ba59c3f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_70.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SvalEqSumOfHasVal
import Definitions.hex_3b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoordsDetermineFamily
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEvLePreimage
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermMemConvLaurent
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficientsStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubringStatement
import Definitions.hex_e8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDeriv
import Theorems.hex_5b.hex_3d.Thm_GlobalTheory_SpecTangent_exists_lift_open
import Theorems.hex_76.hex_92.Thm_GlobalTheory_AmpleSpan_existsUnique_secScal
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_AmpleSpan_formEq_const
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_SpanFrame_valR_of_secScal
import Theorems.hex_26.hex_de.Thm_GlobalTheory_SpecCoord_comp_le_preimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecTangent
open TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace GlobalTheory.SpecTangent
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : LB G.left} (hL : L.IsLB) {U : S.Opens} {N : ℕ}
    {K : Type} [CommRing K] {y : Sp K ⟶ S} (hy : ⊤ ≤ y ⁻¹ᵁ U) :
    ∃ h : pullback G.hom y ⟶ (G.hom ⁻¹ᵁ U).toScheme, h ≫ (G.hom ⁻¹ᵁ U).ι = pullback.fst _ _ ∧
      ∀ b : LB.Sec (Out.powOver G L U N), ∃ s : SecP L (pullback.fst G.hom y) N,
        ∀ (R : Type) [CommRing R] (q : Sp R ⟶ pullback G.hom y) (j : L.ι), ⊤ ≤ (q ≫ pullback.fst _ _) ⁻¹ᵁ L.U j →
          valR (q ≫ h) ((Out.powOver G L U N).U (fun _ => j)) (b.f (fun _ => j)) = sval s q j := by
  obtain ⟨h, e⟩ := exists_lift_open (pullback.fst G.hom y) (G.hom ⁻¹ᵁ U) (by
    rw [← Scheme.Hom.comp_preimage, pullback.condition]
    exact SpecCoord.comp_le_preimage _ _ _ hy)
  refine ⟨h, e, fun b => ?_⟩
  obtain ⟨s, hs, -⟩ := AmpleSpan.existsUnique_secScal hL (φ := fun _ : Fin N => (G.hom ⁻¹ᵁ U).ι) (ε := fun _ => 1)
    (φ' := fun _ : Fin 1 => pullback.fst G.hom y) (ε' := fun _ => (N : ℤ)) (h := h)
    (AmpleSpan.formEq_const e (by simp)) b
  exact ⟨s, fun R _ q j hj => SpanFrame.valR_of_secScal e hs q j hj⟩
end GlobalTheory.SpecTangent
