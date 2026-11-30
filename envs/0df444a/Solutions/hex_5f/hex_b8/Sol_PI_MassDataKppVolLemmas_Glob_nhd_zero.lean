-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Glob_nhd_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:22:33.057875+00:00
-- url     : https://prove2.me/submissions/f92b1c4e-b0f6-483d-8020-115c96d97972

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Theorems.hex_74.hex_54.Thm_PI_MassDataKppVolLemmas_Glob_swap_symm_tmul
import Theorems.hex_73.hex_07.Thm_PI_InvTopW_basisE_mem
import Theorems.hex_f0.hex_c0.Thm_PI_InvTopW_finite_neighbourhood_first
import Theorems.hex_29.hex_5f.Thm_PI_InvTopW_tmul_mem_IntAf
import Theorems.hex_26.hex_e2.Thm_PI_InvTopW_tmul_natCast_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ t in 𝓝 (0 : Af I.F ⊗[I.F] I.E), PI.InvTopW.InNInt I N ((swapE I).symm t) := by
  have : IsModuleTopology (Af I.F) (Af I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have hA := PI.InvTopW.finite_neighbourhood_first I.F N hN
  have hev : ∀ k : Fin 2, ∀ᶠ t in 𝓝 (0 : Af I.F ⊗[I.F] I.E),
      (Glob_basis I).coord k t ∈ {a : FiniteAdeleRing (𝓞 I.F) I.F |
        ∃ z ∈ Formalism.UG.intAd I.F, a = (N : FiniteAdeleRing (𝓞 I.F) I.F) * z} := by
    intro k
    have hc : Continuous ((Glob_basis I).coord k) := IsModuleTopology.continuous_of_linearMap _
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact hA
  filter_upwards [Filter.eventually_all.2 hev] with t ht
  choose z hz hzt using ht
  refine ⟨∑ k, PI.InvTopW.basisE I k ⊗ₜ[I.F] z k,
    Subring.sum_mem _ fun k _ => PI.InvTopW.tmul_mem_IntAf I (PI.InvTopW.basisE_mem I k) (hz k), ?_⟩
  have ht : t = ∑ k, ((Glob_basis I).coord k t) ⊗ₜ[I.F] PI.InvTopW.basisE I k := by
    conv_lhs => rw [← (Glob_basis I).sum_repr t]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Glob_basis, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [ht, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Glob_swap_symm_tmul, hzt k]
  exact PI.InvTopW.tmul_natCast_mul I N _ _
end PI.MassDataKppVolLemmas
