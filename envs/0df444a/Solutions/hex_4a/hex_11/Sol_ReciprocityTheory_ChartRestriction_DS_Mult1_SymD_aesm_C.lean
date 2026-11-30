-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymD.aesm_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:19:59.915552+00:00
-- url     : https://prove2.me/submissions/13c235cf-1c09-4d51-8a52-aaff19e44060

import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Definitions.hex_8a.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PiInvApply
import Theorems.hex_92.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymD_aesm_comp
import Theorems.hex_38.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymD_aesm_adj
import Theorems.hex_67.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymD_aesm_pi
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_cont_gb
import Theorems.hex_65.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_sfin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
  ReciprocityTheory.ChartRestriction.DS.Mult1.SymB ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
variable (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  (hWbar : ∀ h ∈ UWset k r D.z, gbar k r γ h ∈ UWset k r D.z)
include hD hWbar
omit hWbar
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
theorem _root_.solution (hclW : IsClosed (UWset k r D.z)) (hgW : D.μW.map (gb γ) = D.μW) :
    AEStronglyMeasurable (Cf D γ) D.μSS ∧ AEStronglyMeasurable (Cb D γ) D.μSS := by
  have := sfin D.haarW
  have := sfin D.haarN
  have hb := aesm_pi D hclW
  have hbg : AEStronglyMeasurable (fun x : Mt k r => D.π (gbar k r γ (Matrix.of x))) D.μW :=
    hb.comp_quasiMeasurePreserving (μ := D.μW) (f := gb γ)
      (MeasurePreserving.quasiMeasurePreserving ⟨(cont_gb γ).measurable, hgW⟩)
  have hSS : D.μSS = (D.μW.prod D.μN).prod (D.μW.prod D.μN) := by rw [RealPlaceData.μSS, hD.μW_eq]
  have q1 : Measure.QuasiMeasurePreserving (fun p : SS k r => p.1.1) D.μSS D.μW := by
    rw [hSS]; exact Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (fun p : SS k r => p.2.1) D.μSS D.μW := by
    rw [hSS]; exact Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  have a1 := hb.comp_quasiMeasurePreserving q1
  have a2 := hb.comp_quasiMeasurePreserving q2
  have a3 := hbg.comp_quasiMeasurePreserving q1
  have a4 := hbg.comp_quasiMeasurePreserving q2
  exact ⟨aesm_comp a2 (aesm_comp (aesm_adj a1) (aesm_comp a4 (aesm_adj a3))),
    aesm_comp a3 (aesm_comp (aesm_adj a4) (aesm_comp a1 (aesm_adj a2)))⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
