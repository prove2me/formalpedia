-- Prove2me | solution 1 for GlobalTheory.InertThetaCompare.exists_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:33.688268+00:00
-- url     : https://prove2.me/submissions/784899e7-faa6-4a82-ab73-a5108a80f537

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_57.hex_e9.Thm_GlobalTheory_InertThetaCompare_unif_ne_zero
import Theorems.hex_34.hex_dc.Thm_Formalism_UG_P_fSatake_diag_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
local notation "⟪" b "⟫" => (((b : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
namespace GlobalTheory.InertThetaCompare
theorem _root_.solution (hU : IsUnramInv ϖ σ q) {d : List ℤ} (h : Good n d) :
    ∃ t : GU σ n, ⟪t⟫ = Matrix.diagonal fun i : Fin n => ϖ ^ d.getD i.1 0 := by
  obtain ⟨t, ht, -⟩ := P.fSatake_diag_exists (σ := σ) (fun i : Fin n => ϖ ^ d.getD i.1 0) fun i => by
    rw [map_zpow₀, hU.2.2.1, h.rev, ← zpow_add₀ (unif_ne_zero hU), add_neg_cancel, zpow_zero]
  exact ⟨t, ht⟩
end GlobalTheory.InertThetaCompare
