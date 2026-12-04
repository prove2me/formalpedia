-- Prove2me | solution 1 for Formalism.L2.Ker.inC_ioOne_sqAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:50:57.758237+00:00
-- url     : https://prove2.me/submissions/8af7df6e-4e5b-43de-80a0-0e57cc9d1d48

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
import Theorems.hex_9b.hex_b3.Thm_Formalism_L2_Ker_ioEquiv
import Theorems.hex_1e.hex_b8.Thm_Formalism_L2_Ker_toUnit_sqAct
import Theorems.hex_0d.hex_c1.Thm_Formalism_L2_Ker_in_toUnit_mem
import Theorems.hex_9f.hex_9f.Thm_Formalism_L2_Ker_in_toUnit_ioOne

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (hS : SameShift l s) (h : GL (Fin n) ℚ) (p : MvPolynomial (Fin n × Fin n) ℚ)
    (hp : p ∈ nablaSq ℚ n s) :
    in_ioOne ℚ hN l s (sqAct ℚ n s h p) =
      sqAct ℚ N l (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm h) (in_ioOne ℚ hN l s p) := by
  apply (toUnit ℚ N).injective
  have hp' := in_toUnit_mem s p hp
  have hq' : toUnit ℚ n (sqAct ℚ n s h p) ∈ VV ℚ (fun _ : Unit => s) := by
    rw [toUnit_sqAct]; exact polyAction_mem_VV _ _ hp'
  rw [in_toUnit_ioOne hN l s _ hq', toUnit_sqAct N l, in_toUnit_ioOne hN l s _ hp']
  have e := ioEquiv (K := ℚ) hN (fun _ : Unit => l) (fun _ : Unit => s) (fun _ => hS) (fun _ => h)
    ⟨toUnit ℚ n p, hp'⟩ (polyAction_mem_VV _ _ hp')
  rw [← e]
  have e2 : (⟨toUnit ℚ n (sqAct ℚ n s h p), hq'⟩ : VV ℚ (fun _ : Unit => s)) =
      ⟨actP (fun _ : Unit => s) (fun _ => h) (toUnit ℚ n p), polyAction_mem_VV _ _ hp'⟩ := Subtype.ext (toUnit_sqAct n s h p)
  rw [e2]
end Formalism.L2.Ker
