-- Prove2me | solution 1 for GlobalTheory.GridParD.grid_hbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:52.700319+00:00
-- url     : https://prove2.me/submissions/b11a6cc6-c8e9-450f-8174-ac4200acb0bc

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6e.hex_d0.Thm_GlobalTheory_SignedHC_GridData_ofHCParam_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
namespace GlobalTheory.GridParD
theorem _root_.solution : ∀ l, 1 ≤ l → l ≤ (grid D τ).m → (((grid D τ).t : ℚ) + 3) / 2 ≤ (grid D τ).e l - (grid D τ).b l := by
  obtain ⟨-, hb, he⟩ := GridData.ofHCParam_spec (D.hc τ) (sLen D) (gap D) (cen D τ)
  intro l h1 h2
  obtain ⟨l, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by omega⟩
  have := (D.hc τ).gap_be ⟨l, by change _ ≤ D.R.m at h2; omega⟩
  rw [hb, he] at this
  exact this
end GlobalTheory.GridParD
