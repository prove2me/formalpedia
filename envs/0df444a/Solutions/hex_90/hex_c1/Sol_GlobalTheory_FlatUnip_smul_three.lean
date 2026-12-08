-- Prove2me | solution 1 for GlobalTheory.FlatUnip.smul_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:55.666373+00:00
-- url     : https://prove2.me/submissions/a4be72bd-3e72-4c4b-ba39-44b902f8ae09

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
namespace GlobalTheory.FlatUnip
theorem _root_.solution {A : Type} [CommRing A] {ρ m : ℕ} (η : A) (x y : Matrix (Fin m) (Fin ρ) A) (x' y' : Matrix (Fin ρ) (Fin m) A)
    (z : Matrix (Fin m) (Fin m) A) (a b : Matrix (Fin ρ) (Fin ρ) A) (ha : η • a = η • 1) (hb : η • b = η • 1)
    (h : x * x' + z + y * y' = 1) : η • (x * a * x' + z + y * b * y') = η • 1 := by
  have e (x : Matrix (Fin m) (Fin ρ) A) (x' : Matrix (Fin ρ) (Fin m) A) (a : Matrix (Fin ρ) (Fin ρ) A)
      (ha : η • a = η • 1) : η • (x * a * x') = η • (x * x') := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← h, smul_add, smul_add, smul_add, smul_add, e x x' a ha, e y y' b hb]
end GlobalTheory.FlatUnip
