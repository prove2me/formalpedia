-- Prove2me | solution 1 for Formalism.L2.Ker.lx_isTop_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:15.383039+00:00
-- url     : https://prove2.me/submissions/43c064b5-75d6-4b43-a04b-a24bdf450e18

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
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_Ker_lx_zExp_top
import Theorems.hex_d4.hex_5f.Thm_Formalism_L2_Ker_lx_zExp_off
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
namespace Formalism.L2.Ker
theorem _root_.solution (b : ι → Fin n → ℕ) (m : ι × Fin N × Fin N →₀ ℕ) (m' : ι × Fin n × Fin n →₀ ℕ) :
    (IsTop hN b m ∧ m.comapDomain (upVar hN) (upVar_inj hN).injOn = m') ↔
      m = Finsupp.mapDomain (upVar hN) m' + zExp hN b := by
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    ext ⟨τ, a, s⟩
    rw [Finsupp.add_apply]
    by_cases hs : s = iL hN
    · subst hs
      rw [h2, lx_zExp_off hN b _ (Or.inr rfl), Finsupp.mapDomain_of_notMem_range]
      rintro ⟨w, hw⟩
      have := congrArg (fun x => x.2.2) hw
      exact lx_iC_ne_iL hN _ this
    · obtain ⟨s', rfl⟩ := lx_eq_iC_of_ne hN s hs
      by_cases ha : a = iL hN
      · subst ha
        rw [h1, lx_zExp_top, Finsupp.mapDomain_of_notMem_range, zero_add]
        rintro ⟨w, hw⟩
        have := congrArg (fun x => x.2.1) hw
        exact lx_iC_ne_iL hN _ this
      · obtain ⟨a', rfl⟩ := lx_eq_iC_of_ne hN a ha
        have e : ((τ, iC hN a', iC hN s') : ι × Fin N × Fin N) = upVar hN (τ, a', s') := rfl
        rw [e, Finsupp.mapDomain_apply (upVar_inj hN), Finsupp.comapDomain_apply,
          lx_zExp_off hN b _ (Or.inl (lx_iC_ne_iL hN a')), add_zero]
  · rintro rfl
    refine ⟨⟨fun τ s => ?_, fun τ a => ?_⟩, ?_⟩
    · rw [Finsupp.add_apply, lx_zExp_top, Finsupp.mapDomain_of_notMem_range, zero_add]
      rintro ⟨w, hw⟩
      have := congrArg (fun x => x.2.1) hw
      exact lx_iC_ne_iL hN _ this
    · rw [Finsupp.add_apply, lx_zExp_off hN b _ (Or.inr rfl), Finsupp.mapDomain_of_notMem_range, zero_add]
      rintro ⟨w, hw⟩
      have := congrArg (fun x => x.2.2) hw
      exact lx_iC_ne_iL hN _ this
    · ext v
      rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.mapDomain_apply (upVar_inj hN),
        lx_zExp_off hN b _ (Or.inl (lx_iC_ne_iL hN _)), add_zero]
end Formalism.L2.Ker
