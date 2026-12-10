-- Prove2me | solution 1 for GlobalTheory.Mem.LamPosTw.eig_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:48:44.170851+00:00
-- url     : https://prove2.me/submissions/65589978-8c27-4322-9c5d-1e2c930ce474

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLab
import Definitions.hex_80.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspaces
import Definitions.hex_fa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSphericalEigensystemOfFiniteTypeWithParts
import Definitions.hex_76.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigensystemCarriedByFiniteTypeOfMeetsLevelRows
import Definitions.hex_4b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCuspFormSpaceThetaMapEqDataStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapInnerEqLambdaMulRationalVectorsStatement
import Definitions.hex_cb.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapOrthogonalKernelEqRationalSpanStatement
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapLabelPartPreimageRationalSpanStatement
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_7d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerThetaEqLam
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_78.hex_4c.Thm_GlobalTheory_CoreThree_heckeCharacterisation_places_parts_of_weak
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Hk3_schurAll_of_cuspRapidDecay
import Theorems.hex_cd.hex_5a.Thm_GlobalTheory_Mem_R3_LabEig_exists_isSphScalars
import Theorems.hex_f3.hex_fd.Thm_GlobalTheory_Mem_R3_LabEig_isotE_sub
import Theorems.hex_52.hex_a9.Thm_GlobalTheory_Mem_R3_LabEig_isotL_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open Classical
open GlobalTheory.Mem.R3.HasLabelling
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LamPosTw
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.LamPosTw
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : ReadL R F X0 Y), Pins R F cG → Holds R F → HostHyp D → ∀ σ : D.what₂.FT, ∃ c, (∀ b, ∀ U ∈ principalLevelFrame.isotE R.θ Y.PY (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.toRealDat.levR F.lv2 b))) (levChi _ (R.βY 0) (R.dat0 (R.toRealDat.levR F.lv2 b))) R.e0 (principalLevelFrame.rowRepR R.θ (Y.eFT σ)), ∃ x ∈ R.EEc c, R.HE.e x = U) ∧ (∀ i, ∀ U ∈ principalLevelFrame.isotL R.θ (Y.PW i) (R.MW i (sg0 D A3.A)) (levS _ (R.βW i) (R.datWp i (R.toRealDat.levL F.lv2 false (sg0 D A3.A)))) (levChi _ (R.βW i) (R.datWp i (R.toRealDat.levL F.lv2 false (sg0 D A3.A)))) (R.eWf i (sg0 D A3.A)) (principalLevelFrame.rowRepR R.θ (Y.eFT σ)), ∃ x ∈ R.Wc' i c, (R.HW i (sg0 D A3.A)).e x = U) := by
  intro hCRD D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG X0 Y Z hPins hHolds hHost σ
  obtain ⟨hC3, hSF, -, -, hEE, hWc, -⟩ := GlobalTheory.CoreThree.heckeCharacterisation_places_parts_of_weak R F hPins.char
  have hCore := hC3 hHolds.aux.ex
  have hS := GlobalTheory.Hk3.schurAll_of_cuspRapidDecay hCRD R.toRealDat
  have hPY : GlobalTheory.StdFrame.StdPsi Y.hF Y.PY := Y.stdPsi.1
  have hPW : ∀ i, GlobalTheory.StdFrame.StdPsi Y.hF (Y.PW i) := Y.stdPsi.2
  obtain ⟨c, hc⟩ := GlobalTheory.Mem.R3.LabEig.exists_isSphScalars Y.hF (Y.PW ⟨0, Y.hm⟩) (hPW _) (principalLevelFrame.rowRepR R.θ (Y.eFT σ))
  refine ⟨c, fun b U hU => ?_, fun i U hU => ?_⟩
  · obtain ⟨x, hx, hxU⟩ := GlobalTheory.Mem.R3.LabEig.isotE_sub R.toRealDat F.lv2 hCore hS R.SF hSF Y.hF Y.PY Y.PW hPY hPW _ ⟨0, Y.hm⟩ c hc b U hU
    exact ⟨x, by rw [hEE]; exact hx, hxU⟩
  · obtain ⟨x, hx, hxU⟩ := GlobalTheory.Mem.R3.LabEig.isotL_sub R.toRealDat F.lv2 hCore R.SF hSF Y.hF Y.PW hPW _ ⟨0, Y.hm⟩ c hc i U hU
    exact ⟨x, by rw [hWc]; exact hx, hxU⟩
end GlobalTheory.Mem.LamPosTw
