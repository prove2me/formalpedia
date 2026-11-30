-- Prove2me | solution 1 for MassDataIdxSteps.measB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:17.268058+00:00
-- url     : https://prove2.me/submissions/da150100-fc4e-4afa-8e72-f4b2b6cf1c53

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Theorems.hex_8f.hex_85.Thm_MassDataIdxSteps_measOfRed
import Theorems.hex_c6.hex_c5.Thm_MassDataIdxSteps_finite_GL
import Theorems.hex_44.hex_11.Thm_MassDataIdxSteps_kg_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (hH : HaarIdx) (hR : RedIdx) (u : D.what₂.Word) (p : TypX X) (hT : StTop X p)
    (hK : StK X p) (hRed : StRed X p) (hIm : StImB X u p) : StMeasB X u p := by
  obtain ⟨K, hKv, -, hKc, hKgo⟩ := hK
  obtain ⟨ρ, hρs, hρk⟩ := hRed K hKv
  haveI := finite_GL X p
  obtain ⟨B, hBeq, hBker, hBcard⟩ := hIm K hKv ρ hρs hρk
  haveI : (muP X p).IsHaarMeasure := X.measG_norm.2.2.2.1 p.1
  have hKgK : KgX X p ⊆ (K : Set (HAp X p)) := hKv ▸ kg_sub X p
  obtain ⟨hBo, hBK, hmeas, hidx⟩ :=
    measOfRed hH hR hT (muP X p) K ρ hρs (KgX X p) hKgo hKgK hρk B hBker
  rw [hBcard] at hidx
  refine ⟨B.index, ?_, ?_, ?_, ?_, ?_⟩
  · have : (ggC D.R.rS D.R.k (gOf p) : ℝ) =
        ((B.index * (glkC D.R.k (gOf p) * nnC D.R.rS D.R.k (gOf p)) : ℕ) : ℝ) := by
      rw [hidx]; rfl
    rw [this]; push_cast; ring
  · have hpos : 0 < Nat.card (B.map ρ) := Nat.card_pos
    rw [hBcard] at hpos
    exact_mod_cast hpos.ne'
  · rw [← hKv, hmeas, hBeq]
  · rw [← hBeq]
    exact hBo.measure_ne_zero _ ⟨_, 1, B.one_mem, rfl⟩
  · rw [← hBeq]
    exact (measure_mono hBK).trans_lt hKc.measure_lt_top |>.ne
end MassDataIdxSteps
