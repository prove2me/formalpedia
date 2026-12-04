-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.schur_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:40:35.323298+00:00
-- url     : https://prove2.me/submissions/74323af8-3cf1-4d90-9eae-6abedd663ace

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_85.hex_64.Thm_Formalism_MainNotions_BridgeCSchur_schur_UJ
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace PositivityTheory.UnitaryDecomposition
theorem _root_.solution [CompleteSpace H'] {mu : Fin n → ℝ} (hσ : IsDS ε' mu σ) (ν : Measure (UJ ε')) [ν.IsHaarMeasure] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v w v' w' : H', Integrable (fun g : UJ ε' => ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ) ν ∧
      ∫ g : UJ ε', ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ ∂ν = κ * (⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ) := by
  obtain ⟨d, hd, h⟩ := schur_UJ σ hσ.2.1 hσ.2.2.1 hσ.2.2.2.1 hσ.2.2.2.2.1
  have hc := Measure.haarScalarFactor_pos_of_isHaarMeasure ν (muG ε')
  refine ⟨Measure.haarScalarFactor ν (muG ε') / d, div_pos hc hd, fun v w v' w' => ?_⟩
  have e := Measure.isMulLeftInvariant_eq_smul ν (muG ε')
  set c := Measure.haarScalarFactor ν (muG ε')
  rw [e]
  refine ⟨(h v w v' w').1.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure]
  erw [(h v w v' w').2]
  rw [NNReal.smul_def, Complex.real_smul]
  push_cast; ring
end PositivityTheory.UnitaryDecomposition
