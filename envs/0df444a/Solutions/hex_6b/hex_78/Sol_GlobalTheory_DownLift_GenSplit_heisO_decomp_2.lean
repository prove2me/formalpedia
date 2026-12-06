-- Prove2me | solution 2 for GlobalTheory.DownLift.GenSplit.heisO_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:41.411856+00:00
-- url     : https://prove2.me/submissions/4f8efae9-9cd5-4c8a-915a-ee2106382462

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Theorems.hex_4e.hex_3a.Thm_P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193
import Theorems.hex_ce.hex_9e.Thm_GlobalTheory_DownLift_GenSplit_isHalf_one_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_SplitScalar_symplO_eq_zero
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
variable {D : D7}
namespace GlobalTheory.DownLift.GenSplit
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {b : AE D} (hb2 : b * b = b) (hcb : cA D b = b)
    (u u0 : WO S T) (X : WO S T → ℂ) (z : ℂ) (hX : heisO ψ S T (b • u - b • u0) X = z • X) :
    heisO ψ S T u X = ((ψ (symplOH S T (b • u0) (u - b • u0)))⁻¹ * z) •
      heisO ψ S T (b • u0) (heisO ψ S T (u - b • u) X) := by
  have hab : cA D (1 - b) * b = 0 := by rw [map_sub, map_one, hcb, sub_mul, one_mul, hb2, sub_self]
  have horth0 : symplO S T (u - b • u) (b • u - b • u0) = 0 :=
    GlobalTheory.SplitScalar.symplO_eq_zero S T hab (isHalf_one_sub hb2 u)
      (GlobalTheory.SplitScalar.isHalf_sub (GlobalTheory.SplitScalar.isHalf_smul hb2 u) (GlobalTheory.SplitScalar.isHalf_smul hb2 u0))
  have h1 : heisO ψ S T (b • u0) (heisO ψ S T (u - b • u) (heisO ψ S T (b • u - b • u0) X)) =
      ψ (symplOH S T (b • u0) (u - b • u0)) • heisO ψ S T u X := by
    rw [← GlobalTheory.SplitScalar.heisO_add_of_orth ψ S T horth0, GlobalTheory.SplitScalar.heisO_heisO, sub_add_sub_cancel,
      add_sub_cancel]
  rw [hX, GlobalTheory.SplitScalar.heisO_smul, GlobalTheory.SplitScalar.heisO_smul] at h1
  rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ (psi_ne_zero' ψ _), one_smul]
end GlobalTheory.DownLift.GenSplit
