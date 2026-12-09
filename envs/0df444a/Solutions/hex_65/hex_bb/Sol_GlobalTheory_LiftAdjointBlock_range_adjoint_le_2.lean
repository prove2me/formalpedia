-- Prove2me | solution 2 for GlobalTheory.LiftAdjointBlock.range_adjoint_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:03:35.915769+00:00
-- url     : https://prove2.me/submissions/828fb203-683b-4c04-8a39-56d4266ac2e9

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_a4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamilySplitOperatorsEqLabelOperatorsModels
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrimeStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_28.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeAdjointThetaLiftLeBlockEigenspaceSpan
import Theorems.hex_cd.hex_ae.Thm_GlobalTheory_LiftAdjointBlock_adjoint_eigen
import Theorems.hex_00.hex_a8.Thm_GlobalTheory_LiftAdjointBlock_range_adjoint_le_eigSum
import Theorems.hex_99.hex_78.Thm_GlobalTheory_LiftAdjointBlock_pairComm_cutOp
import Theorems.hex_32.hex_a1.Thm_GlobalTheory_LiftAdjointBlock_cutOp_eigen
import Theorems.hex_81.hex_38.Thm_GlobalTheory_LiftAdjointBlock_cutOp_intertwine
import Theorems.hex_bc.hex_2b.Thm_GlobalTheory_LiftAdjointBlock_heckePolyOf_cutOp
import Theorems.hex_85.hex_17.Thm_GlobalTheory_LiftAdjointBlock_exists_isSF
import Theorems.hex_d3.hex_ca.Thm_GlobalTheory_LiftAdjointBlock_span_jV
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_LiftAdjointBlock_eigSum_le
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_LiftAdjointBlock_ops_splitC
import Theorems.hex_14.hex_c2.Thm_GlobalTheory_LiftAdjointBlock_thG_ops
import Theorems.hex_83.hex_81.Thm_GlobalTheory_LiftAdjointBlock_normal_of_normalFam
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_GoodPrimes_good_primes
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_f0.hex_aa.Thm_GlobalTheory_SplitHeckeLabel_split_ops
import Theorems.hex_a7.hex_c1.Thm_GlobalTheory_T_realization_family_normal_operators
import Theorems.hex_02.hex_37.Thm_GlobalTheory_T_sphericalOperators_forms_on_rank_space_normal
import Theorems.hex_9c.hex_00.Thm_GlobalTheory_T_thetaLift_transfer_heckePoly_splitPrime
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.LiftAdjointBlock
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.LiftAdjointBlock
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) {s : ℕ}, GlobalTheory.Chain.LiftInteg D → A.fam.Ok s → Core R F → SchurAll R → ∀ i t, LinearMap.range (LinearMap.adjoint (R.thG i t)) ≤ Submodule.span ℂ (R.jV i t '' ((A.fam.L i t).ZH : Set (A.fam.L i t).S.Forms)) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F s _ hOk hC hS i t
  refine (exists_isSF R).elim fun SF hSF => ?_
  refine (GlobalTheory.T.sphericalOperators_forms_on_rank_space_normal R F hC hS hOk.irr SF hSF i).elim fun h hh => ?_
  have hW := hh.1
  have hN := hh.2.1
  clear hh
  refine ((GlobalTheory.T.realization_family_normal_operators R F hC.lev hC.fam hC.models).2 i t).elim fun hV hh => ?_
  have hVo := hh.1
  have hNV := hh.2
  have hsplit := (GlobalTheory.SplitHeckeLabel.split_ops R F hC.lev hC.fam hC.models).2 i t hV hVo
  have hpoly := GlobalTheory.T.thetaLift_transfer_heckePoly_splitPrime R F hC hS i t
  choose z hz hpol using hpoly
  have hgood := (GlobalTheory.GoodPrimes.good_primes R F hC.lev).2.1
  have hpl := (GlobalTheory.GoodPrimes.good_primes R F hC.lev).2.2.2
  have hG : ∀ P : A.ok t, Good R t (R.pl P) := fun P => (hpl hC.fam t P P.2).1
  have hG0 : ∀ P : A.ok t, Good R A.μ0 (R.pl P) := fun P => (hgood t _ (hG P)).2.2
  have hiW := (hC.models.HW i (sg0 D A)).1
  refine le_trans ?_ (eigSum_le R i t (hOk.lifts i t) (span_jV R hC.models.HV hC.models.jV i t)
    (cutOp (Vc D i).rank fun (P : A.ok t) k => hV (R.pl P) (Finsupp.single (splitLab (Vc D i).rank k) 1)) ?_
    (pairComm_cutOp _ _ fun P k P' k' => hNV.1 _ _ (hG P) (hG P') _ _))
  · refine range_adjoint_le_eigSum (J := {P // Good R A.μ0 P} × (List ℤ →₀ ℂ)) (R.thG i t) _ (fun a => h a.1.1 a.2)
      (fun a b => hN.1 _ _ a.1.2 b.1.2 _ _)
      (fun a => ⟨(a.1, GlobalTheory.Hk3.dualC (Finsupp.mapRange star (star_zero ℂ) a.2)), (hN.2 _ a.1.2 a.2).symm⟩) _ fun x w hw => ?_
    have hex : ∃ a : A.ok t → ℕ → ℂ, ∀ (P : A.ok t) j,
        h (R.pl P) (Finsupp.single (splitLab (Wc D i).rank j) 1) w = a P j • w :=
      ⟨fun P j => x (⟨_, hG0 P⟩, Finsupp.single (splitLab (Wc D i).rank j) 1), fun P j => hw (⟨_, hG0 P⟩, _)⟩
    refine hex.elim fun a ha => ?_
    refine ⟨cutOp (Vc D i).rank fun P k => ∑ j ∈ Finset.range ((Wc D i).rank + 1), z P k j * a P j, fun P => ?_, ?_⟩
    · have e1 := heckePolyOf_cutOp (Vc D i).rank (A.q P)
        (fun (P : A.ok t) k => ∑ j ∈ Finset.range ((Wc D i).rank + 1), z P k j * a P j) P
      exact Dvd.intro_left _ (e1.trans (hpol P (a P))).symm
    · exact cutOp_eigen _ _ _ _ fun P k hk => adjoint_eigen (R.thG i t) (thG_ops R i t hiW hW hVo (hG0 P) (hG P) (hz P k hk))
        (normal_of_normalFam hNV (hG P) _) (normal_of_normalFam hN (hG0 P) _)
        (ops_splitC R i hiW hW (hG0 P) _ (z P k) (a P) w (ha P))
  · exact cutOp_intertwine (V := (A.MtCSD i t).Forms) _ (R.jV i t) (A.heckeL i t) _ hsplit fun P => (hC.fam.degL i t P).2
end GlobalTheory.LiftAdjointBlock
