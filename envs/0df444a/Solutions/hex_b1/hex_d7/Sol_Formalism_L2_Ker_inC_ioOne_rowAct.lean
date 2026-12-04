-- Prove2me | solution 1 for Formalism.L2.Ker.inC_ioOne_rowAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:18.86816+00:00
-- url     : https://prove2.me/submissions/e1ca5a63-9b8a-4738-8347-1db0f22371bf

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
import Theorems.hex_4d.hex_e9.Thm_P2M_Formalism_L2_Ker_det_embGL__210331be951e
import Theorems.hex_d4.hex_d1.Thm_Formalism_L2_Ker_invTrK_inv_coe
import Theorems.hex_60.hex_c9.Thm_Formalism_L2_Ker_embAll_tr
import Theorems.hex_68.hex_32.Thm_Formalism_L2_Ker_inC_ioOne_sqAct
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution (hS : SameShift l s) (g : GL (Fin n) ℚ) (p : MvPolynomial (Fin n × Fin n) ℚ)
    (hp : p ∈ nablaSq ℚ n s) :
    in_ioOne ℚ hN l s (rowAct ℚ g.1 p) =
      rowAct ℚ (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm g : GL (Fin N) ℚ).1 (in_ioOne ℚ hN l s p) := by
  set h : GL (Fin n) ℚ := (inside₂ ℚ n g)⁻¹ with hh
  have h1 : Matrix.transpose h.1 = g.1 := Matrix.transpose_transpose _
  have h2 : Matrix.transpose (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm h : GL (Fin N) ℚ).1 =
      (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm g : GL (Fin N) ℚ).1 := by
    have e := congrArg Units.val (congrFun (embAll_tr (K := ℚ) hN (fun _ : Unit => g)) ())
    rw [invTrK_inv_coe] at e
    have e' : (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm h : GL (Fin N) ℚ).1 =
        Matrix.transpose (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm g : GL (Fin N) ℚ).1 := e.symm
    rw [e', Matrix.transpose_transpose]
  have e := inC_ioOne_sqAct hN l s hS h p hp
  unfold sqAct at e
  rw [h1, h2, map_smul] at e
  have hd : detPow ℚ N (Formalism.MainNotions.PrimeDegreeVariant.embGL ℚ n N hN.symm h) l.detShift = detPow ℚ n h s.detShift := by
    unfold detPow
    rw [det_embGL' hN, hS]
  rw [hd] at e
  have hne : detPow ℚ n h s.detShift ≠ 0 := by unfold detPow; exact Units.ne_zero _
  exact smul_right_injective _ hne e
end Formalism.L2.Ker
