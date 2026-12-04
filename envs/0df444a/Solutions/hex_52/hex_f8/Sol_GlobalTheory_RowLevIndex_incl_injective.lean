-- Prove2me | solution 1 for GlobalTheory.RowLevIndex.incl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:45.623338+00:00
-- url     : https://prove2.me/submissions/3990603c-f896-43ba-b620-a450986bf392

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_5a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowLevelPrincipalFirstBlockIndexEqCard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.RowLevIndex
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.RowLevIndex
theorem _root_.solution : Function.Injective (incl Ch sel mu P) := by
  intro a b e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun x => (x.2 : GLG X.E (R.N R.m - 1) (rowSG Pr sel mu))) e
  exact Prod.ext e1 (Subtype.ext e2)
end GlobalTheory.RowLevIndex
