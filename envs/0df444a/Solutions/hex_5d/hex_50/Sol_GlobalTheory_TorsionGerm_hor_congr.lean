-- Prove2me | solution 1 for GlobalTheory.TorsionGerm.hor_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:36.302633+00:00
-- url     : https://prove2.me/submissions/ab12c139-d754-4003-a5cd-f57ae0fd3cf1

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionGerm
theorem _root_.solution {P : Pt E g} (hτ : τ =ᶠ[𝓝 P.1] τ') (v : E) : hor τ P v = hor τ' P v := by
  have e : flat τ P = flat τ' P := by
    unfold flat; rw [hτ.eq_of_nhds]
  have e2 : (fun b => per (τ b) (flat τ P)) =ᶠ[𝓝 P.1] fun b => per (τ' b) (flat τ' P) := by
    filter_upwards [hτ] with b hb
    rw [hb, e]
  unfold hor; rw [e2.fderiv_eq]
end GlobalTheory.TorsionGerm
