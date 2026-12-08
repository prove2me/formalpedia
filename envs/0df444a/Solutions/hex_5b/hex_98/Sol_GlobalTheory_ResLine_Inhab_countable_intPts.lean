-- Prove2me | solution 1 for GlobalTheory.ResLine.Inhab.countable_intPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:42.335313+00:00
-- url     : https://prove2.me/submissions/1eca7d98-df8f-4486-9dcc-a4d012b2dfaf

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_49.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InfiniteOfConcl_17e4a411c4f12ceb
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSection
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUnique
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMul
import Definitions.hex_89.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolic
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.ResLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.ResLine.Inhab
open GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (conjUnit)
variable {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
namespace GlobalTheory.ResLine.Inhab
theorem _root_.solution : Countable intPts :=
  Function.Injective.countable (f := fun (g : intPts) (j : Fin 2) => (g.2 j).choose) fun a b h =>
    Subtype.ext (Multiplicative.toAdd.injective (funext fun j => by
      rw [(a.2 j).choose_spec, (b.2 j).choose_spec]; exact congrArg _ (congrFun h j)))
end GlobalTheory.ResLine.Inhab
