-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.mem_latV_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:36:03.478934+00:00
-- url     : https://prove2.me/submissions/70a703f3-0bb8-4a2a-9523-58d968f60b7c

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_27.hex_ca.Thm_GlobalTheory_FinPl_Model_eq_single
import Theorems.hex_0d.hex_f6.Thm_GlobalTheory_FinPl_Model_latV_le_int
import Theorems.hex_e4.hex_7b.Thm_GlobalTheory_FinPl_Model_single_mem_latV
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_CMVal_SuppAt_eq_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution (S : HSp D) (L : Lat S) (hL : ∀ x, x ∈ L ↔ ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = x i) (v : Pl D)
    (y : Fin S.rank → AE D) : y ∈ latV S L (· = v) ↔ ∀ i, y i ∈ intAt D (· = v) := by
  refine ⟨fun hy i => latV_le_int S L (fun x => (hL x).1) v hy i trivial, fun hy => ?_⟩
  rw [← Finset.univ_sum_single y]
  refine sum_mem fun i _ => ?_
  rw [eq_single (hy i).1]
  refine single_mem_latV S L v i (fun b => (hL _).2 fun j => ?_) (hy i).2
  by_cases e : j = i
  · subst e; exact ⟨b, by rw [Pi.single_eq_same]⟩
  · exact ⟨0, by rw [Pi.single_eq_of_ne e]; rfl⟩
end GlobalTheory.FinPl.Model
