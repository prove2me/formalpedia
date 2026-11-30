-- Prove2me | solution 1 for GlobalTheory.DZero.finCusp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:23:36.083287+00:00
-- url     : https://prove2.me/submissions/a5ae6728-5c47-4558-a1ac-a05334ceacfd

import Mathlib
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.DZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.DZero
theorem _root_.solution {F : Type} [Field F] {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GL (Fin 1) F) W) : FinCusp τ := by
  rintro S ⟨i, hi⟩ hS
  exact absurd (Finset.eq_univ_iff_forall.2 fun j => Subsingleton.elim i j ▸ hi) hS
end GlobalTheory.DZero
