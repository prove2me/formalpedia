-- Prove2me | solution 1 for PI.AprimeInfW.ginfDens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:57.29368+00:00
-- url     : https://prove2.me/submissions/4cd839c8-5179-4222-8f36-798f1c9e9f2f

import Mathlib
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_65.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpDens
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_96.hex_70.Thm_PI_AprimeInfA_polish_of_lcsc
import Theorems.hex_75.hex_4b.Thm_PI_AprimeInfG_pi_chart_dens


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
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution (h : PlaceCharts) : GinfDens := by
  intro D X u' hb c S ι η _ _ L L₁ ctx
  obtain ⟨α, β, hα, hβ, Φ, Dv, U, T, r, hUm, hΦc, hΦi, hDm, hD0, hdens, hT, hTc, hr, hTU, hphi, hcont, hval⟩ :=
    h X u' hb c S L L₁ ctx
  have : PolishSpace X.B.I.Ginf := PI.AprimeInfA.polish_of_lcsc _
  refine ⟨r, hr, fun p => ∏ v, Dv v (T p v), ?_, hval, fun A hA hAm => ?_⟩
  · exact ContinuousAt.comp (g := fun z : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) => ∏ v, Dv v (z v)) hcont
      hTc.continuousAt
  have himg : phi0 X L L₁ '' A = (fun z v => Φ v (z v)) '' (T '' A) := by
    rw [Set.image_image]
    exact Set.image_congr fun p hp => hphi p (hA hp)
  have hTA : MeasurableSet (T '' A) := T.measurableSet_image.2 hAm
  have hTAU : T '' A ⊆ Set.univ.pi U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hTU p (hA hp)
  have hinj : Set.InjOn (fun z : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) => fun v => Φ v (z v)) (Set.univ.pi U) := by
    intro z hz z' hz' he
    funext v
    exact hΦi v (hz v (Set.mem_univ v)) (hz' v (Set.mem_univ v)) (congr_fun he v)
  have hcΦ : Continuous (fun z : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) => fun v => Φ v (z v)) :=
    continuous_pi fun v => (hΦc v).comp (continuous_apply v)
  have hmeas : MeasurableSet ((fun z : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) => fun v => Φ v (z v)) '' (T '' A)) :=
    hTA.image_of_continuousOn_injOn hcΦ.continuousOn (hinj.mono hTAU)
  refine ⟨himg ▸ hmeas, ?_⟩
  rw [himg, Formalism.L2.SG.ProjRows.muInf,
    PI.AprimeInfG.pi_chart_dens (fun v => Formalism.REAL.muG (X.B.I.ε v)) (fun _ => volume) Φ
      (fun v => (hΦc v).measurable) U hUm hΦi Dv hDm hdens (T '' A) hTAU hTA hmeas,
    ← hT.setLIntegral_comp_emb T.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun v _ => hD0 v _]
end PI.AprimeInfW
