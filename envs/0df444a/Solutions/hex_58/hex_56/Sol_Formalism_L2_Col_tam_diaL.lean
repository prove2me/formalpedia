-- Prove2me | solution 1 for Formalism.L2.Col.tam_diaL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:10.878364+00:00
-- url     : https://prove2.me/submissions/fe4b327d-61b0-4058-90e9-381617f26f28

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_4a.hex_61.Thm_Formalism_L2_Col_Deco_L_dia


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
omit [NeZero n]
namespace Formalism.L2.Col
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) :
    (d.dia1 P a).1.L = d.1.L ∧ (∀ y, (d.dia1 P a).1.f P y = a.1 * d.1.f P y) ∧
      ∀ P' : ST, P' ≠ P → (d.dia1 P a).1.f P' = d.1.f P' := by
  classical
  refine ⟨Deco.L_dia _ _, fun y => ?_, fun P' hP' => ?_⟩
  · show ((Pi.mulSingle P a : DiaG E ST) P).1 * d.1.f P y = _
    rw [Pi.mulSingle_eq_same]
  · funext y
    show ((Pi.mulSingle P a : DiaG E ST) P').1 * d.1.f P' y = _
    rw [Pi.mulSingle_eq_of_ne hP', Units.val_one, one_mul]
end Formalism.L2.Col
