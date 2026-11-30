-- Prove2me | solution 1 for GlobalTheory.T.self_dual_lattice_real_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:43:27.598833+00:00
-- url     : https://prove2.me/submissions/fc15bafc-a039-43d8-a661-8d6bea36ecb8

import Mathlib
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletionStatement
import Theorems.hex_77.hex_d7.Thm_GlobalTheory_UCls_selfDual_latOf_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (g0 : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), SelfDualLat G Λ → IsUA (IsCMField.complexConj E) G g0 → ∃ L : Submodule (𝓞 E) (Fin r → E), (L : Set (Fin r → E)) = latOf (maximalRealSubfield E) g0 (Λ : Set (Fin r → E)) ∧ (hat (maximalRealSubfield E) (L : Set (Fin r → E)) : Set (Fin r → RA (maximalRealSubfield E) E)) = g0.mulVec '' (hat (maximalRealSubfield E) (Λ : Set (Fin r → E)) : Set (Fin r → RA (maximalRealSubfield E) E)) ∧ SelfDualLat G L := by
  first | exact @GlobalTheory.UCls.selfDual_latOf_translate | exact GlobalTheory.UCls.selfDual_latOf_translate | (intros; apply GlobalTheory.UCls.selfDual_latOf_translate <;> assumption)
end _root_.GlobalTheory.T
