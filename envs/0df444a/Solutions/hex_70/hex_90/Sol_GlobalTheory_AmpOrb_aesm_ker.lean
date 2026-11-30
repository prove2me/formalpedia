-- Prove2me | solution 1 for GlobalTheory.AmpOrb.aesm_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:49:22.315505+00:00
-- url     : https://prove2.me/submissions/96df68cf-b029-44da-abbd-f70eb885daff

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
import Theorems.hex_fc.hex_fc.Thm_GlobalTheory_AmpOrb_lA_mem
import Theorems.hex_af.hex_6d.Thm_GlobalTheory_AmpOrb_lB_mem
import Theorems.hex_72.hex_09.Thm_Formalism_FourierDecayAlt_P_B6_inv_continuousOn
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_44.hex_1e.Thm_Formalism_FourierDecayAlt_P_S3dx4_sigma_contOn
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_CellOrbInt_contOn_intg
import Theorems.hex_c8.hex_78.Thm_GlobalTheory_CellOrbInt_meas_pairSet
import Theorems.hex_11.hex_39.Thm_GlobalTheory_UnipUnimod_Bd_inv
import Theorems.hex_6a.hex_83.Thm_GlobalTheory_UnipUnimod_Bd_mul
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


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
variable {k r : ℕ}
open GlobalTheory.CellOrbInt
namespace GlobalTheory.AmpOrb
theorem _root_.solution (L : LocBessel k r) {γ : MatKR k r} (hγ : γ ∈ UH (Hpk k r)) (w v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq)
    (μ : Measure (PairSp k r)) (ρ : Measure (Mt k r)) [SFinite ρ] (hμ : ∀ᵐ p ∂μ, p ∈ pairSet L)
    (hρ : ∀ᵐ x ∂ρ, Matrix.of x ∈ UH (Hpk k r)) : AEStronglyMeasurable (ker L γ w v v' ξ ξ') (μ.prod ρ) := by
  have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k r
  have hσ : PI.UpqRep.IsDSHpk k r L.ε L.lam L.σ := L.hσ
  let U : Set (PairSp k r × Mt k r) := pairSet L ×ˢ {x | Matrix.of x ∈ UH (Hpk k r)}
  have hcl : IsClosed {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} := hG.closed
  have hUm : MeasurableSet U := (meas_pairSet L).prod hcl.measurableSet
  have hUae : ∀ᵐ q ∂(μ.prod ρ), q ∈ U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ, Measure.quasiMeasurePreserving_snd.ae hρ] with p a b
    exact ⟨a, b⟩
  have inv : ∀ f : PairSp k r × Mt k r → MatKR k r, Continuous f → (∀ q ∈ U, f q ∈ UH (Hpk k r)) →
      ContinuousOn (fun q => (f q)⁻¹) U := fun f hf h =>
    (Formalism.FourierDecayAlt.P.B6.inv_continuousOn k r).comp hf.continuousOn h
  have cx : ContinuousOn (fun q : PairSp k r × Mt k r => (Matrix.of q.2 : MatKR k r)) U := continuous_snd.continuousOn
  have cA : ContinuousOn (fun q : PairSp k r × Mt k r => lA γ q.1 * Matrix.of q.2) U :=
    (((inv (fun q => Matrix.of q.1.1.1) continuous_fst.fst.fst fun q hq => hq.1.1.1).mul
      (inv (fun q => Matrix.of q.1.1.2) continuous_fst.fst.snd fun q hq => hq.1.2.1.1)).mul continuousOn_const).mul cx
  have cB : ContinuousOn (fun q : PairSp k r × Mt k r => lB q.1 * Matrix.of q.2) U :=
    ((inv (fun q => Matrix.of q.1.2.1) continuous_fst.snd.fst fun q hq => hq.1.2.2.1.1).mul
      (inv (fun q => Matrix.of q.1.2.2) continuous_fst.snd.snd fun q hq => hq.1.2.2.2.1)).mul cx
  have s1 := (Formalism.FourierDecayAlt.P.S3dx4.sigma_contOn hσ w).comp cA fun q hq => hG.mul_mem _ (lA_mem L hγ hq.1) _ hq.2
  have s2 := (Formalism.FourierDecayAlt.P.S3dx4.sigma_contOn hσ w).comp cB fun q hq => hG.mul_mem _ (lB_mem L hq.1) _ hq.2
  have cM : ContinuousOn (fun q : PairSp k r × Mt k r => opM L γ ξ ξ' q.1) U :=
    (contOn_intg L hγ continuousOn_const).comp continuous_fst.continuousOn fun q hq => hq.1
  have hc : ContinuousOn (ker L γ w v v' ξ ξ') U :=
    ((continuousOn_const.inner (𝕜 := ℂ) s1).mul (continuousOn_const.inner (𝕜 := ℂ) s2).star).smul cM
  haveI : BorelSpace (PairSp k r) := Prod.borelSpace
  haveI : BorelSpace (PairSp k r × Mt k r) := Prod.borelSpace
  have := hc.aestronglyMeasurable (μ := μ.prod ρ) hUm
  rwa [Measure.restrict_eq_self_of_ae_mem hUae] at this
end GlobalTheory.AmpOrb
