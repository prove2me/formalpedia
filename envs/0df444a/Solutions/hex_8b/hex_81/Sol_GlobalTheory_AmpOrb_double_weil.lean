-- Prove2me | solution 1 for GlobalTheory.AmpOrb.double_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:18.692141+00:00
-- url     : https://prove2.me/submissions/cec58a16-85f6-4b6d-a1ba-772c74309416

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrb
namespace GlobalTheory.AmpOrb
theorem _root_.solution {X Y A E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P ν : Measure X) (Q ρ : Measure Y) (μ : Measure A)
    [SFinite P] [SFinite ν] [SFinite Q] [SFinite ρ] [SFinite μ] (a₁ : A → X → X) (a₂ : A → Y → Y)
    (h₁ : MeasurePreserving (fun q : X × A => a₁ q.2 q.1) (ν.prod μ) P)
    (h₂ : MeasurePreserving (fun q : Y × A => a₂ q.2 q.1) (ρ.prod μ) Q)
    (K : X × Y → E) (hK : AEStronglyMeasurable K (P.prod ρ)) (hI : Integrable K (ν.prod Q))
    (hinv : ∀ᵐ t ∂((ν.prod μ).prod ρ), K (a₁ t.1.2 t.1.1, t.2) = K (t.1.1, a₂ t.1.2 t.2)) :
    ∫ y, ∫ x, K (x, y) ∂P ∂ρ = ∫ x, ∫ y, K (x, y) ∂Q ∂ν := by
  have f1 : MeasurePreserving (fun t : (X × A) × Y => (a₁ t.1.2 t.1.1, t.2)) ((ν.prod μ).prod ρ) (P.prod ρ) :=
    h₁.prod (MeasurePreserving.id ρ)
  have f2 : MeasurePreserving (fun t : (X × A) × Y => (t.1.1, a₂ t.1.2 t.2)) ((ν.prod μ).prod ρ) (ν.prod Q) :=
    ((MeasurePreserving.id ν).prod (h₂.comp Measure.measurePreserving_swap)).comp (measurePreserving_prodAssoc ν μ ρ)
  have i2 := f2.integrable_comp_of_integrable hI
  have i1 : Integrable K (P.prod ρ) := (f1.integrable_comp hK).1 (i2.congr (hinv.mono fun t ht => ht.symm))
  rw [← integral_prod_symm _ i1, ← integral_prod _ hI]
  have e1 := integral_map f1.aemeasurable (f := K) (by rw [f1.map_eq]; exact hK)
  have e2 := integral_map f2.aemeasurable (f := K) (by rw [f2.map_eq]; exact hI.1)
  rw [f1.map_eq] at e1
  rw [f2.map_eq] at e2
  rw [e1, e2]
  exact integral_congr_ae hinv
end GlobalTheory.AmpOrb
