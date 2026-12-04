-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.Cob.cp_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:58.173165+00:00
-- url     : https://prove2.me/submissions/f24609f3-6d91-438b-894c-c4a57d6745c7

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_24.hex_77.Thm_GlobalTheory_CompanionTheory_AltForm_cp_sub_left
import Theorems.hex_76.hex_6c.Thm_GlobalTheory_CompanionTheory_AltForm_dd_cp
import Theorems.hex_db.hex_14.Thm_GlobalTheory_CompanionTheory_AltForm_In_sub
import Theorems.hex_bf.hex_2d.Thm_GlobalTheory_CompanionTheory_AltForm_In_zsmul
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
import Theorems.hex_2c.hex_bc.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_of_in

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.AltForm
namespace Cob
theorem _root_.solution (hF : IsFil Φ Fil) {m n p k q : ℕ} (h : n + p = k) {z : Co Φ.A n} {y : Co Φ.A p}
    (hz : Cob Fil m n z) (hy : In (Fil (q : ℤ)) y) (hdy : In (Fil ((q + 1 : ℕ) : ℤ)) (dd p y)) :
    Cob Fil (m + q) k (cp h z y) := by
  cases n with
  | zero =>
    exact Cob.of_in (In.mulc' hF h hz hy (by omega))
  | succ n =>
    obtain ⟨b, hb, he⟩ := hz
    cases k with
    | zero => omega
    | succ k =>
      have h' : n + p = k := by omega
      have e : cp h z y = cp h (z - dd n b) y + dd k (cp h' b y) - ((-1 : ℤ) ^ n) • cp (by omega) b (dd p y) := by
        rw [dd_cp h', cp_sub_left]; abel
      rw [e]
      refine ⟨cp h' b y, In.mulc' hF h' hb hy rfl, ?_⟩
      have e' : cp h (z - dd n b) y + dd k (cp h' b y) - ((-1 : ℤ) ^ n) • cp (by omega) b (dd p y) - dd k (cp h' b y) =
          cp h (z - dd n b) y - ((-1 : ℤ) ^ n) • cp (show n + (p + 1) = k + 1 by omega) b (dd p y) := by abel
      rw [e']
      exact (In.mulc' hF h he hy (by omega)).sub ((In.mulc' hF _ hb hdy (by omega)).zsmul _)
end Cob
end GlobalTheory.CompanionTheory.AltForm
