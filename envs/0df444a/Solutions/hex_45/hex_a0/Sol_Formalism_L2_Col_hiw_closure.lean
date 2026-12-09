-- Prove2me | solution 1 for Formalism.L2.Col.hiw_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:52.542006+00:00
-- url     : https://prove2.me/submissions/3fe7c7ce-a6fb-44a6-b2f1-bf56a5b63603

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution {κ κ' : Type} [Field κ] [Field κ'] (e : κ ≃+* κ') {n : ℕ} (H : Subgroup (GL (Fin n) κ))
    (hH : ∀ M : GL (Fin n) κ, M ∈ H ↔ ∀ p q : Fin n, (q < p → (M : Matrix (Fin n) (Fin n) κ).map e p q = 0) ∧
      (M : Matrix (Fin n) (Fin n) κ).map e p p = 1)
    (y : GL (Fin n) κ') (hy : y ∈ Subgroup.closure (upperUni n κ')) :
    ∃ M ∈ H, (M : Matrix (Fin n) (Fin n) κ).map e = (y : Matrix (Fin n) (Fin n) κ') := by
  have hle : Subgroup.closure (upperUni n κ') ≤ H.map (bc (e : κ →+* κ')) := by
    rw [Subgroup.closure_le]
    intro z hz
    let M : GL (Fin n) κ := bc (e.symm : κ' →+* κ) z
    have hMz : (M : Matrix (Fin n) (Fin n) κ).map e = (z : Matrix (Fin n) (Fin n) κ') := by
      funext p q
      exact e.apply_symm_apply _
    refine ⟨M, (hH M).2 ?_, Units.ext hMz⟩
    rw [hMz]
    exact hz
  obtain ⟨M, hM, hMy⟩ := hle hy
  exact ⟨M, hM, congrArg Units.val hMy⟩
end Formalism.L2.Col
