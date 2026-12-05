-- Prove2me | solution 1 for GlobalTheory.SmoothAverage.smoothFamily_orbit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:02.541146+00:00
-- url     : https://prove2.me/submissions/0aedc6d0-d728-45bc-92fd-aee486261ddc

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_SmVec_WordCont_continuous_word_translate
import Theorems.hex_0c.hex_8e.Thm_GlobalTheory_SmVec_gram_unit
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_SmVec_isURepOn_trRep
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_SmVec_sigma_mem
import Theorems.hex_91.hex_b8.Thm_GlobalTheory_SmVec_word_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem solution [CompleteSpace H] {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ)
    {e : Formalism.REAL.KG ε → ℂ} (he : Continuous e) {w : H} (hw : w ∈ smSub G (trRep σ P)) :
    SmoothFamily G (trRep σ P) fun k : Formalism.REAL.KG ε => e k • σ (Formalism.REAL.toMK k) w := by
  have hm : ∀ k : Formalism.REAL.KG ε, σ (Formalism.REAL.toMK k) w ∈ smSub G (trRep σ P) := fun k =>
    sigma_mem hP h hσ hw (k : Formalism.REAL.UJ ε).2
  refine ⟨fun k => Submodule.smul_mem _ _ (hm k), fun l hl => ?_⟩
  simp only [fun k => word_smul (gram_unit hP h) (isURepOn_trRep hP h hσ) hl (e k) (hm k)]
  exact he.smul ((continuous_word_translate n ε H σ P G hP h hσ l hl w hw).comp continuous_subtype_val)
