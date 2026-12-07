-- Prove2me | solution 2 for GlobalTheory.GaugeTransport.gaugeVol_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:46.72932+00:00
-- url     : https://prove2.me/submissions/bbcb22b4-d4b4-498a-9c0f-ceca6fbde096

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_22.hex_2a.Thm_GlobalTheory_GaugeTransport_exists_unitary_equiv
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_GaugeTransport_covol_map
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_GaugeTransport_covol_smul
import Theorems.hex_48.hex_6d.Thm_GlobalTheory_GaugeTransport_map_pi_smul
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_GaugeTransport_pos_of_isGauge
import Theorems.hex_49.hex_b7.Thm_GlobalTheory_GaugeTransport_exists_inv
import Theorems.hex_fc.hex_6e.Thm_GlobalTheory_GaugeTransport_exists_fin_equiv
import Theorems.hex_0a.hex_05.Thm_GlobalTheory_GaugeTransport_exists_place_equiv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_32.hex_85.Thm_GlobalTheory_AdelicUnimod_adelic_unimodular
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
namespace GlobalTheory.GaugeTransport
theorem _root_.solution : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), (∀ y, e (star y) = star (e y)) → I'.n = I.n → Aᴴ * I.J * A = I'.J.map e → (∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) → ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure], IsGaugeAll I c → IsGaugeAll I' c' → gaugeVol I c μf = gaugeVol I' c' μf' := by
  intro I I' e A xf he hn hA hL c μf _ _ c' μf' _ _ hc hc'
  obtain ⟨A', h1, h2⟩ := exists_inv hn hA (by
    have := (IsUnit.mk0 _ I'.J_det).map (e : I'.E →+* I.E)
    rw [RingHom.map_det] at this
    exact this.ne_zero)
  obtain ⟨Tf, hK, hf⟩ := exists_fin_equiv I I' e A A' xf he h1 h2 hA hL
  choose Tv hv hm using exists_place_equiv I I' e A A' hn h1 h2 hA
  obtain ⟨Tq, hq⟩ := exists_unitary_equiv e (starRingEnd I'.E) (starRingEnd I.E) he I'.J I.J A A' h1 h2 hA
  obtain ⟨Φ, hΦ, hΦm⟩ := map_pi_smul (fun v => Formalism.REAL.muG (I.ε v)) (fun v => Formalism.REAL.muG (I'.ε v))
    (fun v => (c v).toNNReal) (fun v => (c' v).toNNReal) (placeEquiv I I' e)
    (fun v => (Tv v).toHomeomorph.toMeasurableEquiv) (fun v => hm v _ _ (hc v) (hc' _))
  obtain ⟨-, hlc, hsc, hcK, hoK, -⟩ := GlobalTheory.CongTop.adelic_topology I
  let Ψ : I'.Gf ≃ᵐ I.Gf := Tf.toHomeomorph.toMeasurableEquiv
  have hΨ : ∀ g, Ψ g = Tf g := fun _ => rfl
  haveI : (μf'.map Ψ).IsHaarMeasure := Tf.isHaarMeasure_map μf'
  have ha := Measure.isMulLeftInvariant_eq_smul (μf'.map Ψ) μf
  have ha0 := Measure.haarScalarFactor_pos_of_isHaarMeasure (μf'.map Ψ) μf
  generalize Measure.haarScalarFactor (μf'.map Ψ) μf = a at ha ha0
  have hKm : μf' I'.Kset = a * μf I.Kset := by
    have e1 : I'.Kset = Ψ ⁻¹' ((fun x => xf⁻¹ * x) ⁻¹' ((fun x => x * xf) ⁻¹' I.Kset)) := Set.ext hK
    rw [e1, ← Ψ.map_apply, measure_preimage_mul, ha, Measure.coe_nnreal_smul_apply,
      ← Measure.map_apply (measurable_mul_const xf) hoK.measurableSet,
      (GlobalTheory.AdelicUnimod.adelic_unimodular I μf).2.2.2.1 xf]
  let T : I'.GA ≃ᵐ I.GA := Φ.prodCongr Ψ
  have hT : ∀ x, T x = (Φ x.1, Tf x.2) := fun _ => rfl
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    intro x y
    refine Prod.ext (funext fun v => ?_) (map_mul Tf _ _)
    change Φ (x.1 * y.1) v = Φ x.1 v * Φ y.1 v
    rw [hΦ, hΦ, hΦ]
    exact map_mul (Tv v) _ _
  have hΓ : ∀ x, x ∈ I'.GFset ↔ T x ∈ I.GFset := by
    intro x
    have key : ∀ γ : Formalism.UG.UJ (starRingEnd I'.E) I'.J,
        ((∀ v, uMat (x.1 v) = (I'.P v)⁻¹ * γ.1.1.map (I'.φ v) * I'.P v) ∧
          I'.fmat x.2 = γ.1.1.map (Formalism.UG.inclE (F := I'.F) (Af I'.F))) ↔
        ((∀ v, uMat ((T x).1 v) = (I.P v)⁻¹ * (Tq γ).1.1.map (I.φ v) * I.P v) ∧
          I.fmat (T x).2 = (Tq γ).1.1.map (Formalism.UG.inclE (F := I.F) (Af I.F))) := by
      intro γ
      rw [hq, (placeEquiv I I' e).surjective.forall]
      refine and_congr (forall_congr' fun v => ?_) (hf _ _)
      rw [hv, show (T x).1 v = Tv v (x.1 (placeEquiv I I' e v)) from hΦ x.1 v]
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨_, (Tq ⟨γ, hγ⟩).2, (key ⟨γ, hγ⟩).1 h⟩
    · rintro ⟨γ, hγ, h⟩
      refine ⟨_, (Tq.symm ⟨γ, hγ⟩).2, (key _).2 ?_⟩
      rw [Tq.apply_symm_apply]
      exact h
  have hC : ∀ (I : AutInst) (c : InfinitePlace I.F → ℝ), IsGaugeAll I c →
      ENNReal.ofReal (∏ v, c v) = ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) ∧
        ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) ≠ 0 := by
    intro I c hc
    have e1 : ENNReal.ofReal (∏ v, c v) = ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun v _ => (pos_of_isGauge (hc v)).le, ENNReal.coe_finset_prod]
      rfl
    exact ⟨e1, e1 ▸ (ENNReal.ofReal_pos.2 (Finset.prod_pos fun v _ => pos_of_isGauge (hc v))).ne'⟩
  obtain ⟨e1, n1⟩ := hC I c hc
  obtain ⟨e2, n2⟩ := hC I' c' hc'
  have a0 : (a : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.2 ha0.ne'
  unfold gaugeVol
  rw [e1, e2]
  generalize ∏ v, (c v).toNNReal = C at hΦm n1 ⊢
  generalize ∏ v, (c' v).toNNReal = C' at hΦm n2 ⊢
  have hμ : ((C' : ENNReal) • I'.muA μf').map T = ((a : ENNReal) * C) • I.muA μf := by
    unfold AutInst.muA
    rw [← Measure.prod_smul_left]
    refine (Measure.map_prod_map _ _ Φ.measurable Ψ.measurable).symm.trans ?_
    have : Measure.map Φ ((C' : ENNReal) • Measure.pi fun v => Formalism.REAL.muG (I'.ε v)) =
      (C : ENNReal) • Measure.pi fun v => Formalism.REAL.muG (I.ε v) := hΦm
    rw [this, ha, Measure.prod_smul_left, Measure.prod_smul_right, mul_comm, mul_smul]
    rfl
  rw [← covol_smul _ _ _ _ n2 ENNReal.coe_ne_top, ← covol_map T hmul I.GFset I'.GFset hΓ, hμ,
    covol_smul _ _ _ _ (mul_ne_zero a0 n1) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top), hKm,
    mul_assoc, ENNReal.mul_div_mul_left _ _ a0 ENNReal.coe_ne_top]
end GlobalTheory.GaugeTransport
