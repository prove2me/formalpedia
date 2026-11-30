-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.inv_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:56.832448+00:00
-- url     : https://prove2.me/submissions/3e41e410-eba8-4db0-b958-424a2815f3e7

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution {α : Type*} [LinearOrder α] (f : Fin r → α) (u : Matrix (Fin r) (Fin r) ℂ) (hu : IsUnit u.det)
    (h : ∀ a b, f b < f a → u a b = 0) {a b : Fin r} (hab : f b < f a) : u⁻¹ a b = 0 := by
  letI := Matrix.invertibleOfIsUnitDet u hu
  have htri : u.BlockTriangular f := fun i j hij => h i j hij
  exact Matrix.blockTriangular_inv_of_blockTriangular htri hab
end GlobalTheory.Amp.RConj
