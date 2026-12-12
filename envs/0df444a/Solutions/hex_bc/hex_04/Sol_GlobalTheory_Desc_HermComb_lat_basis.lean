-- Prove2me | solution 1 for GlobalTheory.Desc.HermComb.lat_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:04.424128+00:00
-- url     : https://prove2.me/submissions/39fcfa85-8bf3-4ec6-b2c2-ba2f132dce72

import Mathlib
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitEqPositiveSquaresTimesSelfAdjointStatement
import Definitions.hex_27.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfAdjointEndoRelatingHermitianFormsStatement
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianEndoMatrixRationalInLatticeBasisStatement
import Definitions.hex_7e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefRealGramPairHermitianFormsStatement
import Definitions.hex_87.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIdentityTransferToComplexMapStatement
import Definitions.hex_79.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormEqCombinationOfSelfAdjointIdentityStatement
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulAevalMemLatticeOfIntRationalMatrixStatement
import Definitions.hex_c4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenMultipleHermitianPositiveCombination
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.HermComb
namespace GlobalTheory.Desc.HermComb
theorem _root_.solution (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (hd : DiscreteTopology Λ)
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ (Fin g → ℂ)),
      ∀ x, x ∈ Λ ↔ ∀ k, ∃ m : ℤ, e.repr x k = m := by
  haveI : IsZLattice ℝ Λ := ⟨hs⟩
  let b := Module.finBasis ℤ Λ
  refine ⟨_, b.ofZLatticeBasis ℝ Λ, fun x => ⟨fun hx k => ⟨b.repr ⟨x, hx⟩ k, ?_⟩, fun h => ?_⟩⟩
  · exact b.ofZLatticeBasis_repr_apply ℝ Λ ⟨x, hx⟩ k
  · choose m hm using h
    have hx : x = ∑ k, m k • (b k : Fin g → ℂ) := by
      conv_lhs => rw [← (b.ofZLatticeBasis ℝ Λ).sum_repr x]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hm k, Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]
    rw [hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2
end GlobalTheory.Desc.HermComb
