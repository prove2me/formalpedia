-- Prove2me | solution 2 for GlobalTheory.ThK.CuspTransfer.ActsOnFlag.coords
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T04:41:26.464966+00:00
-- url     : https://prove2.me/submissions/eb77e5e3-8d15-4d3c-aba0-830970626d17

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfClosedCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer
variable {R : Type*} [CommRing R] {n m : ℕ} (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R)
variable {x ι} {g g' : Matrix (Fin n) (Fin n) R} {t t' : R} {h h' : Matrix (Fin m) (Fin m) R}
theorem solution (H : ActsOnFlag x ι g t h) {l : Fin n → R} (hl : l ⬝ᵥ x = 1) {L : Matrix (Fin m) (Fin n) R}
    (hL : L * ι = 1) (hLx : L *ᵥ x = 0) : t = l ⬝ᵥ (g *ᵥ x) ∧ h = L * g * ι := by
  refine ⟨?_, ?_⟩
  · rw [H.1, dotProduct_smul, hl, smul_eq_mul, mul_one]
  · ext i j
    have hvec : ∀ z, (L * g * ι) *ᵥ z = h *ᵥ z := by
      intro z
      rcases H.2 z with ⟨a, ha⟩
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec,
        hLx, smul_zero, add_zero]
    have h1 := congr_fun (hvec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, mul_one] using h1.symm
