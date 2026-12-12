-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.algHom_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:04:24.924279+00:00
-- url     : https://prove2.me/submissions/03f87722-4c58-43d6-beb8-a4fe8eecf676

import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_12.hex_49.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_add
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_17.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.PairMembershipBlocks.T5
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution {σ τ R : Type*} [CommSemiring R] (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (s : Set τ)
    (h : ∀ v, φ (X v) ∈ supported R s) (A : MvPolynomial σ R) : φ A ∈ supported R s := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (h v)
end Formalism.MainNotions.PairMembershipBlocks.T5
