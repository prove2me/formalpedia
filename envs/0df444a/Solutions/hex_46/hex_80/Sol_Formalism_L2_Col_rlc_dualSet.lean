-- Prove2me | solution 1 for Formalism.L2.Col.rlc_dualSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:49.424153+00:00
-- url     : https://prove2.me/submissions/4fe63334-a1f1-41a6-9dfc-451684e84481

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) :
    Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) L =
      (Formalism.HermitianLatticesTheory.dual (hStd E n) L : Set (Fin n → E)) := by
  ext y
  show (∀ x ∈ L, Formalism.UG.hform (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) x y ∈ (algebraMap (𝓞 E) E).range) ↔
    y ∈ Formalism.HermitianLatticesTheory.dual (hStd E n) L
  rw [mem_dual]
  refine forall₂_congr fun x _ => ?_
  rw [Submodule.mem_one, hform_one]
  rfl
end Formalism.L2.Col
