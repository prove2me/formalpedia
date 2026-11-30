-- Prove2me | solution 1 for GlobalTheory.SmGL.BlockRename.leviProj_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:31:12.41114+00:00
-- url     : https://prove2.me/submissions/a4463bed-20ea-446f-877f-83e87851049f

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.BlockRename
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {γ γ' n : Type} [Fintype γ] [LinearOrder γ] [Fintype γ'] [LinearOrder γ'] [Fintype n] [DecidableEq n]
  {f : γ' → γ} {m : γ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
namespace GlobalTheory.SmGL.BlockRename
theorem _root_.solution {e : (Σ c, m c) ≃ n} {e₂ : (Σ c', m (f c')) ≃ n}
    (he : ∀ c' x, e₂ ⟨c', x⟩ = e ⟨f c', x⟩) (p : parab k e₂) (q : parab k e) (hpq : (p : GL n k) = q) :
    leviProj k e₂ p = fun c' => leviProj k e q (f c') := by
  funext c'
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [leviProj_apply, leviProj_apply, he, he, hpq]
end GlobalTheory.SmGL.BlockRename
