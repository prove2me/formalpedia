-- Prove2me | solution 1 for Formalism.L2.Col.tam_sameOffC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:44.532125+00:00
-- url     : https://prove2.me/submissions/b21e6cbe-bd7f-4236-b657-49c19e03518b

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_3c.hex_37.Thm_Formalism_L2_Col_rll_over_cases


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 E)} (hov : IsOver v P)
    {A B : Submodule (𝓞 E) (Fin n → E)} (h : ∀ Q : HeightOneSpectrum (𝓞 E), ¬ IsOver v Q → localization₂ Q.asIdeal A = localization₂ Q.asIdeal B)
    (I : Ideal (𝓞 E)) (hI : I = P.asIdeal) : SameOffC I A B := by
  subst hI
  intro q hq h1 h2
  have hb : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField E)
  refine h ⟨q, hq.isPrime, hb⟩ fun hQ => ?_
  rcases rll_over_cases hc hov hQ with e | e
  · exact h1 (congrArg HeightOneSpectrum.asIdeal e)
  · exact h2 ((congrArg HeightOneSpectrum.asIdeal e).trans (conjIdeal_asIdeal P).symm)
end Formalism.L2.Col
