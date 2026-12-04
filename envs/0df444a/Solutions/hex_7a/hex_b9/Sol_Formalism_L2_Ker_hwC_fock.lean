-- Prove2me | solution 1 for Formalism.L2.Ker.hwC_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:50:04.211352+00:00
-- url     : https://prove2.me/submissions/565ce45f-c0f5-48de-85a1-2620a0944503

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
import Theorems.hex_72.hex_25.Thm_Formalism_L2_Ker_fockB_comm
import Theorems.hex_7c.hex_34.Thm_P2M_Formalism_L2_Ker_fockB_smul_left__ecda1a9d706e
import Theorems.hex_76.hex_aa.Thm_Formalism_L2_Ker_lb_fockB_zero_right
import Theorems.hex_87.hex_85.Thm_Formalism_L2_Ker_lb_fockB_add_right
import Theorems.hex_31.hex_00.Thm_Formalism_L2_Ker_lb_fockB_smul_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_5c.hex_ff.Thm_Formalism_L2_DIV_sd_fockB_ten
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (κ : ι → K)
    (hκ : ∀ τ, ∀ f ∈ nablaSq K N (lam τ), fockB f (pOne K hN (lam τ) (sg τ)) = κ τ * fockB f (xiBr K hN (lam τ) (sg τ))) :
    ∀ v ∈ VV K lam, fockB ((∏ τ, κ τ) • xiTen hN K lam sg) v = fockB (ten fun τ => pOne K hN (lam τ) (sg τ)) v := by
  intro v hv
  unfold VV Formalism.GradedWeylDivisibility.tensorLat at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    have e : (∏ s, Formalism.GradedWeylDivisibility.blockEmb K s (F s)) = ten F := rfl
    rw [e, fockB_smul_left', xiTen, sd_fockB_ten, sd_fockB_ten, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [fockB_comm (pOne K hN (lam τ) (sg τ)), hκ τ _ (hF τ), fockB_comm (F τ)]
  | zero => rw [lb_fockB_zero_right, lb_fockB_zero_right]
  | add x y _ _ hx hy => rw [lb_fockB_add_right, lb_fockB_add_right, hx, hy]
  | smul c x _ hx => rw [lb_fockB_smul_right, lb_fockB_smul_right, hx]
end Formalism.L2.Ker
