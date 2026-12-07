-- Prove2me | solution 1 for P2M_GlobalTheory_IwaDecomp_intAt_sum__a2f842645547
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:41:42.686481+00:00
-- url     : https://prove2.me/submissions/8a9ebb37-c013-48f9-ba37-87d69f47b1d7

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Theorems.hex_f7.hex_57.Thm_P2M_GlobalTheory_IwaDecomp_intAt_zero__d672f45fba27
import Theorems.hex_01.hex_5d.Thm_P2M_GlobalTheory_IwaDecomp_intAt_add__abdd9848f616
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}
namespace GlobalTheory.IwaDecomp
theorem _root_.solution {v : Pl D} {ι : Type} (s : Finset ι) (f : ι → AE D) (h : ∀ i ∈ s, f i ∈ intAt D (· = v)) :
    ∑ i ∈ s, f i ∈ intAt D (· = v) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact intAt_zero'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact intAt_add' (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.IwaDecomp
