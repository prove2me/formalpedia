-- Prove2me | solution 1 for GlobalTheory.WeilSplit.stable_cut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:08.13389+00:00
-- url     : https://prove2.me/submissions/28dd24ac-0479-4b50-b320-7885f228ae2b

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_WeilSplit_actO_cut
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_WeilSplit_cut_inv
import Theorems.hex_28.hex_14.Thm_GlobalTheory_WeilSplit_stable_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
theorem solution {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)} {g : GA D S} {h : GA D T}
    (H : ∀ u, u ∈ (latO S T LS LT fun _ => True) ↔ actO S T g h u ∈ latO S T LS LT fun _ => True) :
    ∀ u, u ∈ (latO S T LS LT fun _ => True) ↔
      actO S T (cut b hb hc S g) (cut b hb hc T h) u ∈ latO S T LS LT fun _ => True := by
  have hb' : (1 - b) * (1 - b) = 1 - b := by linear_combination hb
  rw [stable_iff] at H ⊢
  rw [cut_inv, cut_inv]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [actO_cut]
    exact add_mem (GlobalTheory.PlaceModelSum.idem_smul_latO hb (H.1 u hu)) (GlobalTheory.PlaceModelSum.idem_smul_latO hb' hu)
  · rw [actO_cut]
    exact add_mem (GlobalTheory.PlaceModelSum.idem_smul_latO hb (H.2 u hu)) (GlobalTheory.PlaceModelSum.idem_smul_latO hb' hu)
