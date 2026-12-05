-- Prove2me | solution 1 for PI.AprimeInfW.tupStd_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:50:06.63076+00:00
-- url     : https://prove2.me/submissions/667d3064-ae6c-4a8f-a9bc-a595823ddf08

import Mathlib
import Definitions.hex_ca.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupStdOfTwo
import Definitions.hex_31.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_RmulFactsHolds
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Theorems.hex_f1.hex_62.Thm_PI_AprimeInfT_borelSpace_tup
import Theorems.hex_e9.hex_0d.Thm_PI_AprimeInfW_densMu_holds
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_53.hex_74.Thm_PI_AprimeInfW_isOpen_units_tens
import Theorems.hex_7d.hex_d4.Thm_PI_AprimeInfW_kappa_c1_of_smooth
import Theorems.hex_73.hex_47.Thm_PI_AprimeInfW_loc_glue
import Theorems.hex_82.hex_98.Thm_PI_AprimeInfW_matNDH_holds
import Theorems.hex_1a.hex_f4.Thm_PI_AprimeInfW_nearFacts_of
import Theorems.hex_3b.hex_7c.Thm_PI_AprimeInfW_tVal_pos
import Theorems.hex_83.hex_91.Thm_PI_AprimeInfW_tupDet_of
import Theorems.hex_69.hex_02.Thm_PI_AprimeInfW_tupPieces_of
import Theorems.hex_a3.hex_f4.Thm_PI_AprimeInfW_tuple_c1_of_kappa
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
open Classical
theorem tupJac_of_pieces {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT
    (μinf : Measure (TupI X)) (νinf : Measure (HmI X)) fibInf (hP : PushHyp X u' ψ hT μinf νinf fibInf)
    (Ω : Set (HmI X)) (a : HmI X → MfI X) (hC : IsChart X u' hT Ω a) {ι : Type} [Fintype ι]
    (κ : EuclideanSpace ℝ ι → HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) {η : Type} [Fintype η]
    (eH : HmI X ≃ₜ EuclideanSpace ℝ η) (cν : ℝ) (hν : νinf.map eH = ENNReal.ofReal cν • volume)
    (h1 : PolarChartContDiffAt X u' hT a κ eH) (h2 : PsiDet X u' hT a κ eH cν) : TupJac X u' hT μinf νinf a κ := by
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  haveI : BorelSpace (TupI X) :=
    PI.AprimeInfT.borelSpace_tup (F := X.B.I.F) (E := X.B.I.E) (Ainf X.B.I.F) (D.R.rS + 1 + D.R.rS)
  haveI : BorelSpace (HmI X) := ⟨rfl⟩
  obtain ⟨Φ, Dv, hd, hDv, hvol, harith⟩ := h2
  set z0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ η :=
    ((0 : EuclideanSpace ℝ ι), eH (TI X u' hT)) with hz0
  set f := PsiC X u' a κ eH with hf
  have hdetM : (matI X).det ≠ 0 := matNDH_holds X u' ψ hT μinf νinf fibInf hP
  have hsq : 0 < Real.sqrt |(matI X).det| := Real.sqrt_pos.2 (abs_pos.2 hdetM)
  have hcH : 0 < cν := by
    by_contra hne
    have h0 : cν = 0 := by
      rcases (not_lt.1 hne).lt_or_eq with h | h
      · exfalso
        have hz : ENNReal.ofReal cν = 0 := ENNReal.ofReal_of_nonpos h.le
        have := tVal_pos X u'
        rw [← harith] at this
        have hneg : Real.sqrt |(matI X).det| / (Dv * cν) < 0 := div_neg_of_pos_of_neg hsq (mul_neg_of_pos_of_neg hDv h)
        linarith
      · exact h
    have := tVal_pos X u'
    rw [← harith, h0, mul_zero, div_zero] at this
    exact lt_irrefl _ this

  have hvs : (volume : Measure (EuclideanSpace ℝ (KapI X))).map Φ.symm =
      (ENNReal.ofReal Dv)⁻¹ • volume := by
    have e1 : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)) =
        ((volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)).map Φ).map Φ.symm := by
      rw [Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable]
      have : (Φ.symm ∘ Φ : _ → _) = id := funext fun z => Φ.symm_apply_apply z
      rw [this, Measure.map_id]
    rw [hvol, Measure.map_smul] at e1
    have hD0 : ENNReal.ofReal Dv ≠ 0 := by simpa using hDv
    rw [e1, smul_smul, ENNReal.inv_mul_cancel hD0 ENNReal.ofReal_ne_top, one_smul]
  set eT : TupI X ≃ₜ (EuclideanSpace ℝ ι × EuclideanSpace ℝ η) :=
    (tupCoord X).trans Φ.symm.toHomeomorph with heT
  have hμ : μinf.map eT = ENNReal.ofReal (Real.sqrt |(matI X).det| / Dv) • volume := by
    have e : (eT : TupI X → _) = Φ.symm ∘ tupCoord X := rfl
    rw [e, ← Measure.map_map Φ.symm.continuous.measurable (tupCoord X).continuous.measurable,
      densMu_holds X u' ψ hT μinf νinf fibInf hP, Measure.map_smul, hvs, smul_smul,
      ENNReal.ofReal_div_of_pos hDv, div_eq_mul_inv]

  obtain ⟨U, hUn, hder, hinj, hcont, hbase⟩ := loc_glue f z0 Φ h1 hd
  have hPsi : PsiM X u' a κ eT eH = Φ.symm ∘ f := rfl
  obtain ⟨Ω₁, hΩ₁, hΩ₁n, hnear⟩ := nearFacts_of isOpen_units_tens X u' ψ hT μinf νinf fibInf hP Ω a hC
  refine ⟨η, inferInstance, eT, eH, Real.sqrt |(matI X).det| / Dv, cν,
    fun z => (Φ.symm : EuclideanSpace ℝ (KapI X) →L[ℝ] (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)).comp (fderiv ℝ f z), U,
    div_pos hsq hDv, hcH, hμ, hν, hUn, ?_, ?_, hcont, ?_, ?_⟩
  · rw [hPsi]; exact hder
  · rw [hPsi]; exact hinj
  · filter_upwards [hΩ₁n] with T hT1
    exact ⟨(hnear T hT1).1, (hnear T hT1).2 _ (hC.2.2.2 T (hΩ₁ hT1))⟩
  · have hid : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    simp only []
    rw [hbase, hid, abs_one, mul_one, div_div]
    exact harith
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem tupStd_of_pieces (h : TupPieces) : TupStd := by
  intro D X u' ψ hT μinf νinf fibInf hP
  obtain ⟨Ω, a, hC, η, hη, eH, cν, hν, hJ⟩ := h X u' ψ hT μinf νinf fibInf hP
  refine ⟨Ω, a, hC, fun hb c S ι _ L hc hL => ?_⟩
  obtain ⟨h1, h2⟩ := hJ hb c S L hc hL
  exact tupJac_of_pieces X u' ψ hT μinf νinf fibInf hP Ω a hC _ eH cν hν h1 h2
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem tupStd_of_two (h1 : PolarMapContDiffAtBase) (h2 : TupDet) : TupStd := tupStd_of_pieces (tupPieces_of h1 h2)
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem tupStd_of_kap (hK : LieComplementChartContDiffAt) (hLam : LamDet) : TupStd :=
  tupStd_of_two (tuple_c1_of_kappa hK) (tupDet_of hK hLam)
end PI.AprimeInfW
end
end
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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem solution (hK : KapSm) (hLam : LamDet) : TupStd := by
  exact tupStd_of_kap (kappa_c1_of_smooth hK) hLam
