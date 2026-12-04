-- Prove2me | solution 1 for Formalism.L2.Ker.nm_kap_le_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:24:19.589031+00:00
-- url     : https://prove2.me/submissions/3e9b00c5-5ff6-4155-8fb5-9b4d54bdd5ef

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
import Theorems.hex_c9.hex_65.Thm_Formalism_L2_Ker_lm_extremal_ne
import Theorems.hex_b5.hex_92.Thm_Formalism_L2_Ker_nm_kapR
import Theorems.hex_e8.hex_25.Thm_Formalism_L2_Ker_nm_fockF_rename
import Theorems.hex_c4.hex_5c.Thm_Formalism_L2_Ker_nm_rename_hw
import Theorems.hex_fb.hex_2f.Thm_Formalism_L2_Ker_nm_ilZ
import Theorems.hex_11.hex_9d.Thm_Formalism_BranchingDeterminantCap_xi_norm_bound
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos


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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (hI : Br.Interlace hN l s) (hS : SameShift l s) :
    kapBr ℝ hN l s ≤ weylProd (lamZ (lamN hN l)) := by
  have h := xi_norm_bound n (lamN hN l) s.natW (nm_ilZ hN l s hI hS)
  rw [← nm_fockF_rename (lxRho hN) (lxRho_inj hN) (xiB ℂ (lamN hN l) s.natW), lx_xi_rename hN l s hI hS,
    ← nm_fockF_rename (lxRho hN) (lxRho_inj hN) (hw ℂ (Nat.le_succ n) (lamN hN l)), nm_rename_hw] at h
  rw [nm_kapR, div_le_iff₀ (fockPos _ _ (lm_extremal_ne l)).1]
  exact h
end Formalism.L2.Ker
