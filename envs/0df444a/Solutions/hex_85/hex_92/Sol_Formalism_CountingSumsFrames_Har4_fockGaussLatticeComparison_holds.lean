-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Har4.fockGaussLatticeComparison_holds
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:55:13.722367+00:00
-- url     : https://prove2.me/submissions/6f02d42a-4eab-4c9b-9dfe-f77dc843c95a

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
import Definitions.hex_d5.hex_17.Def_Formalism_PolynomialDimension_MultinomialDepth_DiagLaplacianDivPowMemSqrtFockLattice
import Definitions.hex_36.hex_75.Def_Formalism_PolynomialDimension_MultinomialDepth_SqrtFockGaussLatticeComparisonHolds
import Theorems.hex_21.hex_fa.Thm_Formalism_CountingSumsFrames_Har4_mem_latOf_iff
import Theorems.hex_d3.hex_1a.Thm_Formalism_CountingSumsFrames_Har4_glAct_mem_PolAB
import Theorems.hex_0e.hex_aa.Thm_Formalism_CountingSumsFrames_Har4_fock_to_gauss
import Theorems.hex_d1.hex_7c.Thm_Formalism_CountingSumsFrames_Har4_gauss_to_fock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.CountingSumsFrames
open Formalism.CountingSumsFrames.Har4
namespace Formalism.CountingSumsFrames.Har4
theorem _root_.solution : FockGaussXY := by
  intro K _ _ k A B p R g hk hp hR f hf
  have hf' : glAct g⁻¹ f ∈ PolAB K k A B := glAct_mem_PolAB g⁻¹ f hf
  constructor
  · intro h
    rw [mem_latOf_iff] at h ⊢
    rw [map_smul]
    exact fock_to_gauss R hf' h
  · intro h
    rw [mem_latOf_iff] at h ⊢
    rw [map_smul]
    exact gauss_to_fock R hp hR hf' h
end Formalism.CountingSumsFrames.Har4
