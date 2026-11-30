-- Prove2me | solution 1 for GlobalTheory.CycDense.cyc_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:38:13.209919+00:00
-- url     : https://prove2.me/submissions/d1e0f22e-4571-4be8-87c4-c6967dc36c0c

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_39.hex_75.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuadraticInequalityBoundHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ChainBound
import Theorems.hex_a8.hex_70.Thm_GlobalTheory_CycDense_exp_stable
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_a6.hex_02.Thm_Formalism_REAL_genExp
import Theorems.hex_4d.hex_55.Thm_Formalism_REAL_mem_compactSpan_self
import Theorems.hex_11.hex_e6.Thm_Formalism_REAL_pfilFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CycDense
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CycDense
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ V) (μ : Fin n → ℝ) (c : ℝ) (u : V), IsURepOn (UJset ε) σ → IsDer ε σ V E → IsIrredOn (UJset ε) σ → u ≠ 0 → KHighest ε E μ u → FiniteDimensional ℂ (kSpan ε E u) → Cas E u = (c : ℂ) • u → Dense (((cyc E u).map V.subtype : Submodule ℂ H) : Set H) := by
  intro n ε H _ _ _ σ V E μ c u hσ hD hirr hu0 hu hfd hc
  obtain ⟨hp0, -, -, -, hle, -, -⟩ := pfilFacts (↥V) n ε E u hD.1
  have hstab : ∀ g ∈ UJset ε, ∀ v ∈ ((cyc E u).map V.subtype).topologicalClosure,
      σ g v ∈ ((cyc E u).map V.subtype).topologicalClosure := by
    intro g hg v hv
    obtain ⟨Z, Y, hZ, hY, rfl⟩ := genExp n ε g hg
    have hZ' : NormedSpace.exp Z ∈ UJset ε := by
      have h1 := expUJ n ε Z hZ.1 1
      rw [Complex.ofReal_one, one_smul] at h1
      exact h1
    have hY' : NormedSpace.exp Y ∈ UJset ε := by
      have h1 := expUJ n ε Y hY.1 1
      rw [Complex.ofReal_one, one_smul] at h1
      exact h1
    rw [hσ.1.2 _ hZ' _ hY', ContinuousLinearMap.comp_apply]
    exact exp_stable hσ hD hu hfd hc hZ.1 _ (exp_stable hσ hD hu hfd hc hY.1 v hv)
  rcases hirr _ (Submodule.isClosed_topologicalClosure _) hstab with h | h
  · exfalso
    have hu1 : (u : H) ∈ ((cyc E u).map V.subtype).topologicalClosure := by
      apply Submodule.le_topologicalClosure
      apply Submodule.mem_map_of_mem
      apply hle 0
      rw [hp0]
      exact mem_compactSpan_self ε E u
    rw [h, Submodule.mem_bot] at hu1
    exact hu0 (Submodule.coe_eq_zero.mp hu1)
  · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h
end GlobalTheory.CycDense
