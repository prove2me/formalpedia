-- Prove2me | solution 1 for GlobalTheory.PlaceTop.scaledRunLatticesInSupLattices_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T03:29:13.793917+00:00
-- url     : https://prove2.me/submissions/fde7b7f8-2de5-4883-b0a3-da15939529ec

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProofStatement
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBoundStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProof
import Theorems.hex_30.hex_97.Thm_GlobalTheory_PlaceTop_integralityCondition_of_addedPoints_secondNorm
import Theorems.hex_c6.hex_f8.Thm_GlobalTheory_T_nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum
import Theorems.hex_9c.hex_c5.Thm_GlobalTheory_T_scaledShortLattice_le_of_shortGenerator_bound
import Theorems.hex_fd.hex_3c.Thm_GlobalTheory_T_scaledThetaLattice_le_supLattice_every_weight
import Theorems.hex_d7.hex_1e.Thm_GlobalTheory_T_shortGeneratorPlaceValuationBound_proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
namespace GlobalTheory.PlaceTop
set_option maxHeartbeats 4000000
theorem integralityCondition_algebraicPoints (D : D7) (T : Top D) (h : LawsP T) (hs : LawsSh T) (j : ℕ) (hj : InR D j)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (ho : Oriented T EX) (p : ℕ) (hp : ∀ n, (T.dδ j n).pd = p)
    (ka wL wF : WeightFamilies.Wt D j) (T₀ nP : ℕ) (hF : IsF' ka wL wF T₀ nP) :
    H2 (recPJ h j hj) (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF T₀) ka wL wF := by
  have key : ∀ (w : WeightFamilies.Wt D j) (k : ℕ), (∀ τ i, w.aP τ i = wF.aP τ i + k * wL.aP τ i) →
      (∀ τ i, w.aM τ i = wF.aM τ i + k * wL.aM τ i) →
      (recPJ h j hj).Thc ((zOwnP D p w : 𝓞 (recB h.toLawsCore).KO) * nnW (recB h.toLawsCore) hinj EX wL ^ k *
        nnW (recB h.toLawsCore) hinj EX wF *
        (pPow D (k * c2 D wL + c2 D wF) (k * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF)
          (k * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF) : 𝓞 (recB h.toLawsCore).KO)) w ≤
        (recB h.toLawsCore).Mlat j w := by
    intro w k h1 h2
    obtain ⟨e, a, b⟩ := GlobalTheory.T.nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum D (recB h.toLawsCore) hinj EX j wL wF w k h1 h2
    refine GlobalTheory.T.scaledShortLattice_le_of_shortGenerator_bound GlobalTheory.T.shortGeneratorPlaceValuationBound_proof D T h hs j hj hinj EX ho w _ _ _ a b ?_
    rw [hp, e]
    exact congrArg (· * _) (mul_assoc _ _ _)
  refine ⟨GlobalTheory.T.scaledThetaLattice_le_supLattice_every_weight D T h j hj hinj EX ho wL, ?_, ?_, ?_⟩
  · refine GlobalTheory.T.scaledShortLattice_le_of_shortGenerator_bound GlobalTheory.T.shortGeneratorPlaceValuationBound_proof D T h hs j hj hinj EX ho wF _ _ _ le_rfl le_rfl ?_
    rw [hp]
    rfl
  · exact key (wadd wF (wsmul (WeightFamilies.dimY D j) wL)) (WeightFamilies.dimY D j) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact key ka T₀ (fun τ i => by have := hF.2.1 τ i; zify; linarith)
      (fun τ i => by have := hF.2.2 τ i; zify; linarith)
end GlobalTheory.PlaceTop
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
open GlobalTheory GlobalTheory.PlaceTop
theorem solution : ScaledLatticesInSupLattices := by
  intro D T h hs j hj hinj EX ho p hp ka wL wF T₀ nP hF
  have H := integralityCondition_algebraicPoints D T h hs j hj hinj EX ho p hp ka wL wF T₀ nP hF
  exact ⟨H, fun n => integralityCondition_of_addedPoints_secondNorm n _ _ _ _ ka wL wF H⟩
