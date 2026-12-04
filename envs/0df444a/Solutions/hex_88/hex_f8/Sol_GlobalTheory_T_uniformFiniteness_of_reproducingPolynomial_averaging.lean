-- Prove2me | solution 1 for GlobalTheory.T.uniformFiniteness_of_reproducingPolynomial_averaging
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:13:26.911322+00:00
-- url     : https://prove2.me/submissions/fd7d2083-340b-4e4f-8ec1-5f4488e486eb

import Mathlib
import Definitions.hex_f2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveragin
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_9f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveraginStatement
import Theorems.hex_a0.hex_83.Thm_GlobalTheory_PsCo_PcEF_UF_irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages
import Theorems.hex_02.hex_f7.Thm_GlobalTheory_PsCo_PcEF_UF_unitaryRep_upq_matrixFunction
import Theorems.hex_df.hex_00.Thm_GlobalTheory_PsCo_PcEF_finDimStable_isSumOfKTypes
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped InnerProductSpace
private theorem matrixExpAt {n : ℕ} (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (h : inG ε X) :
    toM (expG ε X t) = NormedSpace.exp ((t : ℂ) • X) := by
  rw [expG, dif_pos h]
  exact IsUnit.unit_spec _
private theorem finiteFromAveraging : Repro → GlobalTheory.PsCo.PcEF.UF.PolyAvgP → UFin := by
  intro hR hPA n ε U _ _ _ π hπ hirr d
  obtain ⟨σ, hσ, hσirr, hσπ⟩ := GlobalTheory.PsCo.PcEF.UF.unitaryRep_upq_matrixFunction n ε U π hπ hirr
  obtain ⟨L, hLf, hL⟩ := GlobalTheory.PsCo.PcEF.UF.irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages GlobalTheory.PsCo.PcEF.finDimStable_isSumOfKTypes
    hPA n ε U σ hσ hσirr d
  obtain ⟨Q, hQd, hQ⟩ := hR n ε d
  have := hLf
  refine ⟨L.map (ReciprocityTheory.ChartRestriction.DS.smD ε σ).subtype, inferInstance, fun v hv => ?_, fun v hv Z hZ => ?_⟩
  · have hint : Integrable (fun k : KG ε => ev (toMK k) Q • σ (toMK k) v) (muK ε) := by
      have hc : Continuous (fun k : KG ε => ev (toMK k) Q • σ (toMK k) v) := by
        refine Continuous.smul ?_ ?_
        · exact (MvPolynomial.continuous_eval Q).comp (continuous_pi fun i => by
            rcases i with x | x
            · exact (continuous_apply x.2).comp ((continuous_apply x.1).comp (by fun_prop))
            · exact continuous_star.comp ((continuous_apply x.2).comp ((continuous_apply x.1).comp (by fun_prop))))
        · have : (fun k : KG ε => σ (toMK k) v) = fun k : KG ε => π (k : UJ ε) v := funext fun k => by
            rw [← hσπ]
          rw [this]
          exact (hπ.continuous_apply v).comp continuous_subtype_val
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have key : ∫ k : KG ε, ev (toMK k) Q • σ (toMK k) v ∂(muK ε) = v := by
      refine ext_inner_left ℂ fun l => ?_
      rw [← integral_inner hint]
      obtain ⟨P, hPd, hP⟩ := hv l
      have e1 : ∀ k : KG ε, ⟪l, ev (toMK k) Q • σ (toMK k) v⟫_ℂ = ev (toMK k) Q * ev (toMK k) P := by
        intro k
        rw [inner_smul_right, show σ (toMK k) = π (k : UJ ε) from hσπ _, hP]
      simp_rw [e1]
      rw [← hQ P hPd]
      have h1 := hP 1
      simp only [map_one, OneMemClass.coe_one] at h1
      change ev (toMK (1 : KG ε)) P = _
      rw [← h1]
      rfl
    rw [← key]
    exact hL Q hQd v
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    have hD := (ReciprocityTheory.ChartRestriction.DS.isDerivedOn_smE hσ).deriv Z hZ w
    refine ⟨_, hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)⟩
    simp only [Submodule.coe_subtype]
    rw [← hσπ, matrixExpAt ε Z t hZ]


theorem solution : GlobalTheory.PsCo.Pc3.Repro → (∀ (n : ℕ) (ε : Fin n → Bool) (d : ℕ), ∃ A : Set (Fin n → ℝ), A.Finite ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), ReciprocityTheory.ChartRestriction.DS.IsURepOn (ReciprocityTheory.ChartRestriction.DS.UJset ε) σ → ∀ u : H, ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧ Formalism.MainNotions.S.IsKStableOn ε σ S ∧ (∀ P : GlobalTheory.PsCo.Pc1.Poly n, P.totalDegree ≤ d → ∫ k : Formalism.REAL.KG ε, GlobalTheory.PsCo.Pc1.ev (Formalism.REAL.toMK k) P • σ (Formalism.REAL.toMK k) u ∂(Formalism.REAL.muK ε) ∈ S) ∧ ∀ (μ : Fin n → ℝ) (s : H), s ∈ S → s ≠ 0 → Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s → μ ∈ A) → GlobalTheory.PsCo.Pc3.UFin := by
  exact finiteFromAveraging
