-- Prove2me | solution 1 for Formalism.L2.Ker.inC_ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:06:24.37724+00:00
-- url     : https://prove2.me/submissions/8197e8b2-2bfa-46f4-9da3-cde982161477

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
import Theorems.hex_74.hex_bd.Thm_Formalism_L2_Ker_inC_cyc
import Theorems.hex_a6.hex_5e.Thm_Formalism_L2_Ker_inC_cBr
import Theorems.hex_61.hex_81.Thm_Formalism_L2_Ker_inC_rename_rowAct
import Theorems.hex_75.hex_cd.Thm_Formalism_L2_Ker_inC_ioOne_hw
import Theorems.hex_b1.hex_d7.Thm_Formalism_L2_Ker_inC_ioOne_rowAct
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key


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
theorem _root_.solution (hI : Interlace hN l s) (hS : SameShift l s)
    (io : ↥(dualWeyl ℚ n n s.natW) →ₗ[ℚ] MvPolynomial (Fin (n + 1) × Fin n) ℚ)
    (heq : ∀ (g : Matrix (Fin n) (Fin n) ℚ) (f f' : ↥(dualWeyl ℚ n n s.natW)),
      (f' : MvPolynomial (Fin n × Fin n) ℚ) = rowAct ℚ g (f : MvPolynomial (Fin n × Fin n) ℚ) →
        io f' = rowAct ℚ (Formalism.BranchingDeterminantCap.extM ℚ g) (io f))
    (hhw : ∀ h : ↥(dualWeyl ℚ n n s.natW), (h : MvPolynomial (Fin n × Fin n) ℚ) = hw ℚ le_rfl s.natW →
      io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamN hN l)) (fun i => (s.natW i : ℤ)) : ℤ) : ℚ) •
        Formalism.BranchingDeterminantCap.xiB ℚ (lamN hN l) s.natW) :
    ∀ (v : MvPolynomial (Fin n × Fin n) ℚ) (hv : v ∈ dualWeyl ℚ n n s.natW),
      rename (lxRho hN) (io ⟨v, hv⟩) = in_ioOne ℚ hN l s v := by
  obtain ⟨io', hio'⟩ := LinearMap.exists_extend io
  have hio : ∀ p (hp : p ∈ dualWeyl ℚ n n s.natW), io' p = io ⟨p, hp⟩ := by
    intro p hp
    rw [← hio']
    rfl
  set d : MvPolynomial (Fin n × Fin n) ℚ →ₗ[ℚ] MvPolynomial (Fin N × Fin N) ℚ :=
    (rename (lxRho hN) : _ →ₐ[ℚ] _).toLinearMap ∘ₗ io' - in_ioOne ℚ hN l s with hd
  have hdv : ∀ p, d p = rename (lxRho hN) (io' p) - in_ioOne ℚ hN l s p := fun p => rfl
  have hsg : Antitone s.natW := natW_antitone s
  have key := inC_cyc s.natW hsg d ?_ ?_
  · intro v hv
    have := key v hv
    rw [hdv, hio v hv, sub_eq_zero] at this
    exact this
  · rw [hdv, hio _ (hwMem ℚ n n le_rfl s.natW hsg), hhw _ rfl, map_smul, lx_xi_rename hN l s hI hS, inC_cBr hN l s hS]
    have := inC_ioOne_hw hN l s hI hS
    unfold extremal at this
    rw [this, sub_self]
  · intro g p hp h0
    rw [hdv, hio p hp, sub_eq_zero] at h0
    have hp2 := dualWeylRowStable ℚ n n s.natW g.1 p hp
    rw [hdv, hio _ hp2, heq g.1 ⟨p, hp⟩ ⟨_, hp2⟩ rfl, inC_rename_rowAct, h0, inC_ioOne_rowAct hN l s hS g p hp, sub_self]
end Formalism.L2.Ker
