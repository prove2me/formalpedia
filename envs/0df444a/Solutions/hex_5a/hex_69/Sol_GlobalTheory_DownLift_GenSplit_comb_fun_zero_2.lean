-- Prove2me | solution 2 for GlobalTheory.DownLift.GenSplit.comb_fun_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:07.761023+00:00
-- url     : https://prove2.me/submissions/28b86cfb-bb7e-42d7-be25-c8631b9342d9

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_DownLift_GenSplit_heisO_fun_zero
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum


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
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (c : WO S T →₀ ℂ) :
    comb ψ S T c (0 : WO S T → ℂ) = 0 := by
  unfold comb Finsupp.sum
  exact Finset.sum_eq_zero fun u _ => by
    show c u • heisO ψ S T u 0 = 0
    rw [heisO_fun_zero, smul_zero]
end GlobalTheory.DownLift.GenSplit
