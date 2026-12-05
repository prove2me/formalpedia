-- Prove2me | solution 1 for GlobalTheory.DownLift.GenSplit.comb_sum_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:34:31.405608+00:00
-- url     : https://prove2.me/submissions/52de46c4-a434-4a29-bed2-042572e0368c

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Theorems.hex_bb.hex_0d.Thm_GlobalTheory_DownLift_GenSplit_comb_eq_linearCombination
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
theorem solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {ι : Type} (s : Finset ι) (r : ι → WO S T)
    (z : ι → ℂ) (X : WO S T → ℂ) :
    comb ψ S T (∑ i ∈ s, Finsupp.single (r i) (z i)) X = ∑ i ∈ s, z i • heisO ψ S T (r i) X := by
  rw [comb_eq_linearCombination, map_sum]
  simp only [Finsupp.linearCombination_single]
