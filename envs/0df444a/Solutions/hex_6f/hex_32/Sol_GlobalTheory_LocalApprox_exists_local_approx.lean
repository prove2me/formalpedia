-- Prove2me | solution 1 for GlobalTheory.LocalApprox.exists_local_approx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:50.034854+00:00
-- url     : https://prove2.me/submissions/815ba440-7795-4425-ac23-6fdfc8343805

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_98.hex_16.Thm_GlobalTheory_LocalApprox_cutAt_cons
import Theorems.hex_0c.hex_cf.Thm_GlobalTheory_LocalApprox_cutAt_empty
import Theorems.hex_7e.hex_bd.Thm_GlobalTheory_LocalApprox_cutAt_mem_GfC
import Theorems.hex_5c.hex_24.Thm_GlobalTheory_LocalApprox_cutAt_mem_St
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_LocalApprox_cutAt_supp
import Theorems.hex_81.hex_ce.Thm_GlobalTheory_LocalApprox_isPlaceIdem_single
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_LocalApprox_mt_cutAt
import Theorems.hex_17.hex_22.Thm_GlobalTheory_LocalApprox_placeIdem_mul_idemE
import Theorems.hex_cd.hex_ab.Thm_GlobalTheory_LocalApprox_tendsto_cutAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem solution : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)), ∀ g ∈ GfC V, finE V g ∈ St β → ∃ γ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V, Filter.Tendsto γ Filter.atTop (nhds g) ∧ ∀ s, γ s ∈ Subgroup.closure {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k} ∧ ∀ v ∈ s, ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V (γ s) i j = algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V g i j := by
  intro D V β g hg hst
  refine ⟨cutAt V g, tendsto_cutAt V hg, fun s => ⟨?_, fun v hv ε hε i j => ?_⟩⟩
  · induction s using Finset.cons_induction with
    | empty =>
      rw [cutAt_empty]
      exact Subgroup.one_mem _
    | cons v s h ih =>
      rw [cutAt_cons V g h]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨cutAt_mem_GfC V g {v}, cutAt_mem_St V β hst {v}, v,
        pairA D.host.F 0 (indA D.host.F {v}), isPlaceIdem_single v, cutAt_supp V g {v}⟩) ih
  · rw [mt_cutAt]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hx := placeIdem_mul_idemE (D := D) hv hε
    linear_combination ((Formalism.L2.Theta.mt V g) i j - (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j) * hx
