-- Prove2me | solution 1 for GlobalTheory.ChernWeight.lineGram_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:19.872517+00:00
-- url     : https://prove2.me/submissions/b64e5ee8-f4aa-4fc5-8985-f388851cd66c

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Theorems.hex_2d.hex_1b.Thm_GlobalTheory_ChernWeight_adaptedGram_posDef
import Theorems.hex_28.hex_25.Thm_GlobalTheory_ChernWeight_adaptedGram_smooth
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ChernWeight
theorem _root_.solution {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
    {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ} (hH : IsPosFrame U H)
    (hA : IsFlagFamily Y U π A) {y : E} (hy : y ∈ Y) (i : Fin n) :
    ContDiffAt ℝ 2 (fun x => (lineGram H π A i x () ()).re) y := by
  have hs : MContDiffAt 2 (fun x => stepGram (adaptedGram H π A x) i) y :=
    ((adaptedGram_smooth hH hA hy).of_le (by norm_cast)).submatrix _ _
  have hp : (stepGram (adaptedGram H π A y) i).PosDef := by
    refine (adaptedGram_posDef hH hA hy).submatrix ?_
    rintro (a | a) (b | b) hab
    · exact congrArg _ (Fin.castLE_injective i.2.le hab)
    · exact absurd (congrArg Fin.val hab) a.2.ne
    · exact absurd (congrArg Fin.val hab) b.2.ne'
    · rfl
  have hu : IsUnit (subGram (stepGram (adaptedGram H π A y) i)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_subGram hp).isUnit
  exact reCLM.contDiff.contDiffAt.comp y (hs.quotGram hu () ())
end GlobalTheory.ChernWeight
