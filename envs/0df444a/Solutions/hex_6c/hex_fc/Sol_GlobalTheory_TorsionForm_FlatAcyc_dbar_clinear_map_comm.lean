-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dbar_clinear_map_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:43:35.670843+00:00
-- url     : https://prove2.me/submissions/525d4c3a-9702-47ce-b651-ef3576cc0cc6

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m m' : ℕ} (L : Ext m →L[ℝ] Ext m') (hL : ∀ (c : ℂ) w, L (c • w) = c • L w)
    {F : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P) (v : V) :
    d01 (fun Q => L (F Q)) P v = L (d01 F P v) := by
  have : fderiv ℝ (fun Q => L (F Q)) P = L.comp (fderiv ℝ F P) :=
    (L.hasFDerivAt.comp P hF.hasFDerivAt).fderiv
  simp only [d01, this, ContinuousLinearMap.comp_apply, hL, map_add]
end GlobalTheory.TorsionForm.FlatAcyc
