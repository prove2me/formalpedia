-- Prove2me | solution 1 for GlobalTheory.KerWt.wtPol_le_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:52:05.301394+00:00
-- url     : https://prove2.me/submissions/08602741-c71c-4b34-bbf1-00a9f0585146

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_5f.hex_53.Thm_GlobalTheory_KerWt_atPos_fixed
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_KerWt_atPos_prod
import Theorems.hex_6b.hex_16.Thm_GlobalTheory_KerWt_coeff_psi_mem
import Theorems.hex_5e.hex_37.Thm_GlobalTheory_KerWt_mem_TS_empty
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
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
theorem solution [Fintype ι] [Infinite K] (ν : ι → Fin n → ℕ) :
    WtPol K ν ≤ tensorLat K K fun τ => dualWeyl K n n (ν τ) := by
  classical
  intro Q hQ
  have key : ∀ S : Finset ι, Q ∈ TS (fun τ => dualWeyl K n n (ν τ)) S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact mem_TS_empty _ Q
    | insert τ S _ ih =>
      obtain ⟨T, hT⟩ := Submodule.exists_isCompl (dualWeyl K n n (ν τ))
      set π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
        (dualWeyl K n n (ν τ)).subtype ∘ₗ Submodule.projectionOnto _ T hT with hπ
      have hfix : atPos τ π Q = Q := by
        refine atPos_fixed τ π Q fun r => ?_
        have h := Submodule.projectionOnto_apply_left hT (⟨coeff r (psi τ Q), coeff_psi_mem hQ τ r⟩ : dualWeyl K n n (ν τ))
        have h' : Submodule.projectionOnto _ T hT (coeff r (psi τ Q)) = ⟨coeff r (psi τ Q), coeff_psi_mem hQ τ r⟩ := h
        rw [hπ, LinearMap.comp_apply, h']
        rfl
      have hle : TS (fun τ => dualWeyl K n n (ν τ)) S ≤ (TS (fun τ => dualWeyl K n n (ν τ)) (insert τ S)).comap (atPos τ π) := by
        unfold TS
        rw [Submodule.span_le]
        rintro P ⟨F, hF, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, atPos_prod]
        refine Submodule.subset_span ⟨_, fun σ hσ => ?_, rfl⟩
        by_cases h : σ = τ
        · subst h
          rw [Function.update_self]
          exact (Submodule.projectionOnto _ T hT (F σ)).2
        · rw [Function.update_of_ne h]
          exact hF σ ((Finset.mem_insert.1 hσ).resolve_left h)
      have := hle ih
      rw [Submodule.mem_comap, hfix] at this
      exact this
  have h := key Finset.univ
  unfold TS at h
  unfold tensorLat
  refine Submodule.span_mono ?_ h
  rintro P ⟨F, hF, rfl⟩
  exact ⟨F, fun s => hF s (Finset.mem_univ s), rfl⟩
