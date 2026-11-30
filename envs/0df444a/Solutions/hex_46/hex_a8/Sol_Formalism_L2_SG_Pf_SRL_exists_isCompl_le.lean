-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.exists_isCompl_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:36.994607+00:00
-- url     : https://prove2.me/submissions/405089ac-dee1-4e97-90af-784c7c3f7836

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution {R' K : Submodule k V} (h : R' ⊔ K = ⊤) : ∃ W : Submodule k V, IsCompl R' W ∧ W ≤ K := by
  obtain ⟨W0, hW0⟩ := Submodule.exists_isCompl (R' ⊓ K)
  refine ⟨W0 ⊓ K, ⟨?_, ?_⟩, inf_le_right⟩
  · rw [disjoint_iff, eq_bot_iff, ← hW0.inf_eq_bot]
    exact le_inf (inf_le_inf_left _ inf_le_right) (inf_le_right.trans inf_le_left)
  · have hm : (R' ⊓ K) ⊔ (W0 ⊓ K) = K := by
      rw [← sup_inf_assoc_of_le W0 (inf_le_right : R' ⊓ K ≤ K), hW0.sup_eq_top, top_inf_eq]
    rw [codisjoint_iff, eq_top_iff, ← h]
    refine sup_le le_sup_left ?_
    calc K = (R' ⊓ K) ⊔ (W0 ⊓ K) := hm.symm
      _ ≤ R' ⊔ (W0 ⊓ K) := sup_le_sup_right inf_le_left _
end Formalism.L2.SG.Pf.SRL
