-- Prove2me | solution 1 for GlobalTheory.T.locCount_eq_card_congruence_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:19:49.186677+00:00
-- url     : https://prove2.me/submissions/d4fa1a77-5417-4714-93af-50ec8e852ea0

import Mathlib
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_a8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotientStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_TamOne_locCount_eq_card_congRel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)), Λ.FG → ∀ (v : HeightOneSpectrum (𝓞 F)) (k : ℕ), locCount σ J Λ v k = Nat.card (Quot (congRel σ J Λ v ((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))))) := by
  first | exact @GlobalTheory.TamOne.locCount_eq_card_congRel | exact GlobalTheory.TamOne.locCount_eq_card_congRel | (intros; apply GlobalTheory.TamOne.locCount_eq_card_congRel <;> assumption)
end _root_.GlobalTheory.T
