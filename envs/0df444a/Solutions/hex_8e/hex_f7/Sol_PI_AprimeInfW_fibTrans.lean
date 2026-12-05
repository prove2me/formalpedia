-- Prove2me | solution 1 for PI.AprimeInfW.fibTrans
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:31.043083+00:00
-- url     : https://prove2.me/submissions/5de70b33-56ee-4af7-bd46-94bf194935a8

import Mathlib
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_4a.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInvT
import Theorems.hex_d7.hex_bb.Thm_PI_AprimeInfW_continuous_gramRP
import Theorems.hex_e4.hex_54.Thm_PI_AprimeInfW_continuous_smul_tupI
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_18.hex_ab.Thm_PI_AprimeInfW_gramR_smulI
import Theorems.hex_3c.hex_5a.Thm_PI_AprimeInfW_indI_smul_iff
import Theorems.hex_20.hex_aa.Thm_PI_AprimeInfW_isOpen_IndI
import Theorems.hex_4e.hex_9d.Thm_PI_AprimeInfW_measurable_smul_tupI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
theorem solution {D : D7} (X : HidaSetting D) (μinf : Measure (TupI X)) (νinf : Measure (HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS)))
    (fibInf : HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS) → Measure (TupI X))
    (hfib : IsFibreFamily μinf (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) Subtype.val (IndI X) νinf Set.univ fibInf)
    (g : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) (hS : μinf.map (fun y => g • y) = μinf) :
    IsFibreFamily μinf (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) Subtype.val (IndI X) νinf Set.univ
      (fun b => (fibInf b).map (fun y => g • y)) := by
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  have hm : Measurable (fun y : TupI X => g • y) := measurable_smul_tupI X g
  have hinv : ∀ b : HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS), (fun y : TupI X => g • y) ⁻¹' ((gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) ⁻¹' {(b : Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin (D.R.rS + 1 + D.R.rS)) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E))} ∩ IndI X) =
      (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) ⁻¹' {(b : Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin (D.R.rS + 1 + D.R.rS)) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E))} ∩ IndI X := by
    intro b; ext y
    simp only [mem_preimage, mem_inter_iff, mem_singleton_iff, gramR_smulI, indI_smul_iff]
  have hmeasA : ∀ b : HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS), MeasurableSet ((gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) ⁻¹' {(b : Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin (D.R.rS + 1 + D.R.rS)) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E))} ∩ IndI X) := fun b =>
    (isClosed_singleton.preimage (continuous_gramRP (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)).measurableSet.inter
      (isOpen_IndI X).measurableSet
  have hU' : (fun y : TupI X => g • y) ⁻¹' IndI X = IndI X := by
    ext y; exact indI_smul_iff X g y
  refine ⟨fun b => ?_, fun φ hφ => ?_, fun φ hc hs hU => ?_⟩
  · rw [Measure.map_apply hm (hmeasA b).compl, preimage_compl, hinv b]
    exact hfib.1 b
  · calc ∫⁻ v in IndI X, φ v ∂μinf = ∫⁻ v in IndI X, φ v ∂(μinf.map (fun y => g • y)) := by rw [hS]
      _ = ∫⁻ v in IndI X, φ (g • v) ∂μinf := by
          rw [setLIntegral_map (isOpen_IndI X).measurableSet hφ hm, hU']
      _ = ∫⁻ b, ∫⁻ v, φ (g • v) ∂(fibInf b) ∂νinf := hfib.2.1 _ (hφ.comp hm)
      _ = ∫⁻ b, ∫⁻ v, φ v ∂((fibInf b).map (fun y => g • y)) ∂νinf := by
          congr 1; funext b; rw [lintegral_map hφ hm]
  · have hc' : Continuous (fun v => φ (g • v)) := hc.comp (continuous_smul_tupI X g)
    have hs' : HasCompactSupport (fun v => φ (g • v)) := hs.comp_homeomorph (smulH X g)
    have hU2 : tsupport (fun v => φ (g • v)) ⊆ IndI X := by
      rw [show (fun v => φ (g • v)) = φ ∘ smulH X g from rfl, tsupport_comp_eq_preimage]
      intro y hy
      exact (indI_smul_iff X g y).1 (hU hy)
    obtain ⟨hI, hC⟩ := hfib.2.2 _ hc' hs' hU2
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
      exact hI b hb
    · have e : (fun b => ∫ v, φ v ∂((fibInf b).map (fun y => g • y))) =
          fun b => ∫ v, φ (g • v) ∂(fibInf b) := by
        funext b; rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
      rw [e]
      exact hC
