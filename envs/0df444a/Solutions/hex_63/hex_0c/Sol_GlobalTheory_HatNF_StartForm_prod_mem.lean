-- Prove2me | solution 1 for GlobalTheory.HatNF.StartForm.prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:21.848663+00:00
-- url     : https://prove2.me/submissions/6e539a67-a6ee-4d45-83c4-9024f7f6793f

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_ef.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWord
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.StartForm
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace GlobalTheory.HatNF.StartForm
theorem _root_.solution (L : LevelData A r) (f : Fin r → A) (hf : ∀ i, f i ∈ L.fns) :
    (List.ofFn f).prod ∈ Submonoid.closure L.fns := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact Submonoid.subset_closure (hf i)
end GlobalTheory.HatNF.StartForm
