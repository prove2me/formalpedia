-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.hat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:34.667253+00:00
-- url     : https://prove2.me/submissions/e482fc21-ae32-4f6d-a865-50111f4407e4

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℚ V] (L : Set V)
    {z : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af} (hz : z ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat) {t : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af ⊗[ℚ] V}
    (ht : t ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L) : z • t ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L := by
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨z', hz', x, hx, rfl⟩ := ht
    exact AddSubgroup.subset_closure ⟨z * z', mul_mem hz hz', x, hx, by simp [smul_tmul']⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
end GlobalTheory.NormLevelCompare
