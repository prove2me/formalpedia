-- Prove2me | solution 1 for GlobalTheory.HCChar.Model.ds_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:29.511343+00:00
-- url     : https://prove2.me/submissions/f25224be-ba63-422f-8ee9-1315f38b8dc3

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Theorems.hex_83.hex_07.Thm_GlobalTheory_HCChar_Model_isGlobalChar_detPow
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_HCChar_Model_dsChar_lamDet
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_FormalDegree_Model_isDS_detPow
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_FormalDegree_Model_lamDet_hc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.FlagMeas.Model (e2 W2)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar GlobalTheory.HCChar.Model
namespace GlobalTheory.HCChar.Model
theorem _root_.solution (n : ℕ) (s : Bool) (m : ℤ) (μ : Measure (UJ fun _ : Fin n => s)) [μ.IsHaarMeasure] :
    IsHCParam (lamDet n m) ∧ IsDS (fun _ : Fin n => s) (lamDet n m) (detPow n m) ∧
      ∀ h : IsURepOn (UJset fun _ : Fin n => s) (detPow n m), ∃ Θ, IsGlobalChar μ (ujRep h) Θ ∧
        ∀ θ : Fin n → ℝ, IsRegSS (ujMat (fun _ : Fin n => s) (torusPt _ θ)) →
          Θ (torusPt _ θ) = dsChar (fun _ : Fin n => s) (lamDet n m) θ :=
  ⟨lamDet_hc n m, isDS_detPow n s m, fun h => ⟨_, isGlobalChar_detPow _ μ m h,
    fun θ hθ => (dsChar_lamDet n s m θ hθ).symm⟩⟩
end GlobalTheory.HCChar.Model
