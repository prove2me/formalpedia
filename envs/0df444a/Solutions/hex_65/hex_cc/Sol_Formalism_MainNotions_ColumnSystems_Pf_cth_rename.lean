-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cth_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:01.03304+00:00
-- url     : https://prove2.me/submissions/c73463df-fd69-41f5-bd69-f14bd445d1dd

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Theorems.hex_b7.hex_8e.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_monomial
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {τ : Type} (f : τ → σ) (hf : Function.Injective f) (x : τ) (n : ℕ) (y : MvPolynomial τ K) :
    cth (f x) n (rename f y) = rename f (cth x n y) := by
  induction y using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [rename_monomial, cth_monomial, cth_monomial, rename_monomial, Finsupp.mapDomain_apply hf]
  | add p q hp hq => rw [map_add, cth_add, cth_add, map_add, hp, hq]
end Formalism.MainNotions.ColumnSystems.Pf
