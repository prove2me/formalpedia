-- Prove2me | solution 1 for GlobalTheory.CokerLift.psi_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:14.961801+00:00
-- url     : https://prove2.me/submissions/26a4c697-0a18-4152-9048-221b66ba77af

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
import Theorems.hex_1e.hex_4d.Thm_GlobalTheory_CokerLift_psi_frob_mul
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CokerLift
open PowerSeries GlobalTheory.BK Matrix
variable {K : Type} [NormedField K]
namespace GlobalTheory.CokerLift
theorem _root_.solution {ι κ : Type} [Fintype ι] (l : ℕ) [Fact l.Prime] (Y : Matrix κ ι K⟦X⟧)
    (m : ι → K⟦X⟧) :
    (fun i => psi l ((Y.map (frob K l) *ᵥ m) i)) = Y *ᵥ fun j => psi l (m j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, psi_frob_mul]
end GlobalTheory.CokerLift
