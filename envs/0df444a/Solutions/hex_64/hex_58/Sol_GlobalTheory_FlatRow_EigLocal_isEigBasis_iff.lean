-- Prove2me | solution 1 for GlobalTheory.FlatRow.EigLocal.isEigBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:50.839374+00:00
-- url     : https://prove2.me/submissions/eca8b040-4edc-417c-8348-a6e9431de9b9

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_00.hex_2a.Thm_GlobalTheory_FlatRow_EigLocal_isEigVec_iff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_EigBasisExtend_isEigVec_iff
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre
variable {R R' O : Type} [CommRing R] [CommRing R'] [CommRing O] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
  [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
variable [IsCommMonObj A] [IsCommMonObj A']
namespace GlobalTheory.FlatRow.EigLocal
theorem _root_.solution (a : OAct O A) (χ : O →+* R) {m : ℕ} (v : Fin m → Lie a) :
    EigenvectorLieDegree.IsEigBasis a χ (fun i => (v i).hom) ↔ (∀ i x, x • v i = χ x • v i) ∧
      ∀ w : Lie a, (∀ x, x • w = χ x • w) → ∃! c : Fin m → R, w = ∑ i, c i • v i := by
  refine and_congr (forall_congr' fun i => isEigVec_iff a χ _) ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · exact (existsUnique_congr fun c => (Lie.isLieComb_iff c v _).trans Lie.ext_iff.symm).1
      (h w.hom ((isEigVec_iff a χ w).2 hw))
  · exact (existsUnique_congr fun c => (Lie.isLieComb_iff c v _).trans (Lie.ext_iff (v := Lie.mk a w hw.1)).symm).2
      (h (Lie.mk a w hw.1) ((isEigVec_iff a χ _).1 hw))
end GlobalTheory.FlatRow.EigLocal
