-- Prove2me | solution 1 for Formalism.L2.Ker.inD_brInt_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:51:02.262323+00:00
-- url     : https://prove2.me/submissions/e33f400f-35e0-449f-947f-430771b299fc

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_f2.hex_06.Thm_Formalism_L2_Ker_brOne_mem
import Theorems.hex_ff.hex_bc.Thm_Formalism_L2_Ker_in_ioOne_mem
import Theorems.hex_7e.hex_87.Thm_Formalism_L2_Ker_inD_adj
import Theorems.hex_e2.hex_f5.Thm_Formalism_GradedWeylDivisibility_dualWeylIntRat
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (H : inD_IoInt hN l s) (f₀ : MvPolynomial (Fin N × Fin N) ℤ) (hf₀ : f₀ ∈ delSq ℤ N l) :
    ∃ g ∈ delSq ℤ n s, map (Int.castRingHom ℚ) g = brOne ℚ hN l s (map (Int.castRingHom ℚ) f₀) := by
  have hF : map (Int.castRingHom ℚ) f₀ ∈ nablaSq ℚ N l :=
    dualWeylMap ℤ ℚ _ N N _ f₀ (weylLeDual ℤ N N le_rfl _ (natW_antitone l) hf₀)
  refine (factDelDualNabla n s _ (brOne_mem hN l s _)).1 fun g hg => ?_
  obtain ⟨w₀, hw₀⟩ := H g hg
  have hg' : map (Int.castRingHom ℚ) g ∈ nablaSq ℚ n s := dualWeylMap ℤ ℚ _ n n _ g hg
  rw [inD_adj hN l s _ hF _ hg', hw₀]
  have hw : w₀ ∈ nablaSq ℤ N l := by
    refine (dualWeylIntRat N N _ w₀).2 ?_
    rw [← hw₀]
    exact in_ioOne_mem hN l s _
  exact (factDelDualNabla N l _ hF).2 ⟨f₀, hf₀, rfl⟩ w₀ hw
end Formalism.L2.Ker
