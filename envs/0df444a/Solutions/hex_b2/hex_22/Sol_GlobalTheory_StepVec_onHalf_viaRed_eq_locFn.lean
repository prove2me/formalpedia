-- Prove2me | solution 1 for GlobalTheory.StepVec.onHalf_viaRed_eq_locFn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:00:45.653857+00:00
-- url     : https://prove2.me/submissions/5bf932c1-79ed-4444-adc9-2c00580cb7c6

import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_3b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceMatrixCoordinateOnHalf
import Definitions.hex_ee.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitHalfResidueReductionFunctionEqFrameLocal
import Theorems.hex_b6.hex_54.Thm_GlobalTheory_PlaceCoord_toEAf_mem
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_09.hex_8c.Thm_GlobalTheory_SplitProjChart_chart_rdA
import Theorems.hex_e9.hex_f1.Thm_GlobalTheory_StepVec_HalfCmp_gl_map_val
import Theorems.hex_08.hex_96.Thm_GlobalTheory_StepVec_HalfCmp_toEAf_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor GlobalTheory.StepVec
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.StepVec.HalfCmp
theorem solution : ∀ (D : D7) (v : FinPl D) (φ : SplitProj D v) (e : AE D) (PP : Formalism.L2.DIV.Pl D.host.E)
    (r : v.adicCompletionIntegers D.host.F →+* Formalism.L2.DIV.kP PP), IsIdemOf φ e → IsProjAt φ PP → IsRedMap φ PP r →
    ∀ (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    (ω : Matrix (Fin T.rank) (Fin S.rank) (Formalism.L2.DIV.kP PP) → ℂ),
      onHalf φ S T (frCo φ βS) (frCo φ βT) e (viaRed r ω) = locFn S T βS βT e PP ω := by
  intro D v φ e PP r he hP hr S T βS βT ω
  obtain ⟨hchart, hcomp, -⟩ := GlobalTheory.SplitProjChart.chart_rdA D v φ e he
  funext t
  set N := frMapO S T βS βT t with hNdef
  have h1 : mapCo φ S T (frCo φ βS) (frCo φ βT) t = N.map (rdE φ) := by
    rw [hNdef]
    unfold mapCo frCo frMapO
    rw [Matrix.map_mul, Matrix.map_mul, ← map_inv, gl_map_val, gl_map_val, Matrix.map_map]
    congr 2
    ext i j
    simp [Function.comp, hcomp]
  unfold onHalf locFn
  by_cases hh : IsHalf e t
  swap
  · rw [if_neg hh, if_neg (fun h => hh h.1)]
  rw [if_pos hh, h1]
  have hfix : ∀ i j, toEAf D e * N i j = N i j := by
    intro i j
    have : toEAf D e • N = N := by
      rw [hNdef]; unfold frMapO
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext k l
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_mul, hh k l]
    exact congrFun (congrFun this i) j
  have hiff : (∀ i j, (N.map (rdE φ)) i j ∈ v.adicCompletionIntegers D.host.F) ↔ IsIntM N := by
    constructor
    · intro h i j
      obtain ⟨a, ha⟩ := toEAf_surjective (N i j)
      have h2 : GlobalTheory.SplitHecke.IsInt (GlobalTheory.SplitHecke.Ov D v) (rdA φ a) := by
        rw [GlobalTheory.SplitHecke.isInt_Ov, ← hcomp, ha]; exact h i j
      have h3 := (hchart.2.2.2 a).2 h2
      have h4 := GlobalTheory.PlaceCoord.toEAf_mem h3
      rwa [map_mul, ha, hfix] at h4
    · intro h i j
      exact (hr.2.2.2 (N i j) (h i j)).1
  unfold viaRed
  by_cases hI : IsIntM N
  · rw [dif_pos (hiff.2 hI), if_pos ⟨hh, hI⟩]
    congr 1
    ext i j
    obtain ⟨hm, hm'⟩ := hr.2.2.2 (N i j) (hI i j)
    simp only [Matrix.of_apply, Matrix.map_apply]
    unfold redM
    rw [dif_pos (hI i j), ← hm']
  · rw [dif_neg (fun h => hI (hiff.1 h)), if_neg (fun h => hI h.2)]
