-- Prove2me | solution 1 for GlobalTheory.St.G.FirstFactorFrame.fst_pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:06.845001+00:00
-- url     : https://prove2.me/submissions/ea74f96d-4102-4975-b294-f9a85b29209f

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
theorem solution {n : ℕ} (X : Fin n → v.adicCompletion F) (Jc : Fin n → Fin n → v.adicCompletion F)
    (B : Fin n → Fin n → v.adicCompletion F) (M : Matrix (Fin n) (Fin n) (v.adicCompletion F)) (j : Fin n) :
    ∑ a, ∑ c, X a * Jc a c * (∑ l, B l c * M l j) = ∑ l, M l j * ∑ a, ∑ c, X a * Jc a c * B l c := by
  calc ∑ a, ∑ c, X a * Jc a c * (∑ l, B l c * M l j) = ∑ a, ∑ c, ∑ l, M l j * (X a * Jc a c * B l c) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ a, ∑ l, ∑ c, M l j * (X a * Jc a c * B l c) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ l, ∑ a, ∑ c, M l j * (X a * Jc a c * B l c) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]
