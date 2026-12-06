-- Prove2me | solution 1 for PositivityTheory.ThKEst.coefSum_of_annih
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:57:35.036317+00:00
-- url     : https://prove2.me/submissions/334fb9e4-a3c3-4175-b325-94f696e114a7

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumA
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_d6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSubgroupCountableAndExistsStrictFundamen
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_f8.hex_59.Thm_GlobalTheory_CompanionTheory_ThetaCoord_Cont_schA_bound
import Theorems.hex_6f.hex_2a.Thm_GlobalTheory_StdCharFromIsStd_isCharAF
import Theorems.hex_ee.hex_6b.Thm_GlobalTheory_WeilM_summable_norm_of_mem_schA
import Theorems.hex_1b.hex_4c.Thm_PositivityTheory_ThKEst_CS_Dual_poisson_le
import Theorems.hex_8f.hex_ef.Thm_PositivityTheory_ThKEst_CS_discrete
import Theorems.hex_f8.hex_cc.Thm_PositivityTheory_ThKEst_CS_dual
import Theorems.hex_9d.hex_7f.Thm_PositivityTheory_ThKEst_CS_exists_dom
import Theorems.hex_9c.hex_c6.Thm_PositivityTheory_ThKEst_CS_ratH_dot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open CS
theorem solution (hA : Annih) : CoefSum := by
  intro F _ _ κ _ ψ hstd μ hμ
  have hψ := GlobalTheory.StdCharFromIsStd.isCharAF hstd
  have : SecondCountableTopology (AF F) := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  have : BorelSpace (κ → AF F) := ⟨rfl⟩
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have := discrete (F := F) (κ := κ)
  have hd := dual (κ := κ) hψ (hA F ψ hstd)
  obtain ⟨D, hD⟩ := exists_dom (ratH F κ).range μ
  obtain ⟨c, hc, hP⟩ := hd.poisson_le hD
  refine ⟨c, hc, fun Φ₁ h₁ Φ₂ h₂ => ?_⟩
  obtain ⟨c₁, b₁⟩ := GlobalTheory.CompanionTheory.ThetaCoord.Cont.schA_bound h₁
  obtain ⟨c₂, b₂⟩ := GlobalTheory.CompanionTheory.ThetaCoord.Cont.schA_bound h₂
  have s₁ : Summable fun ξ => ‖Φ₁ (ratH F κ ξ)‖ := summable_norm_of_mem_schA F h₁
  have s₂ : Summable fun ξ => ‖(starRingEnd ℂ) (Φ₂ (ratH F κ ξ))‖ := by
    simp only [Complex.norm_conj]
    exact summable_norm_of_mem_schA F h₂
  have hx : ∀ x : κ → F, ‖∑' ξ, Φ₁ (ratH F κ ξ + ratH F κ x) * (starRingEnd ℂ) (Φ₂ (ratH F κ ξ))‖ₑ ≤
      ENNReal.ofReal c * ∑' y : κ → F, ‖coef F ψ μ Φ₁ Φ₂ (ratH F κ x, ratH F κ y)‖ₑ := by
    intro x
    refine (hP (fun u => Φ₁ (u + ratH F κ x) * (starRingEnd ℂ) (Φ₂ u))
      ((c₁.comp (continuous_id.add continuous_const)).mul (Complex.continuous_conj.comp c₂)) fun K hK => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨u, hu, hub⟩ := b₁ K hK
      obtain ⟨v, hv, hvb⟩ := b₂ K hK
      obtain ⟨M, hM⟩ := hu.tendsto_cofinite_zero.bddAbove_range_of_cofinite
      refine ⟨fun ξ => M * v ξ, hv.mul_left M, fun ξ a ha => ?_⟩
      have h1 : ‖Φ₁ (ratH F κ ξ + a + ratH F κ x)‖ ≤ M := by
        rw [add_right_comm, ← map_add]
        exact (hub (ξ + x) a ha).trans (hM ⟨_, rfl⟩)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul h1 (hvb ξ a ha) (norm_nonneg _) ((norm_nonneg _).trans h1)
    · congr 1
      refine tsum_congr fun y => ?_
      have h2 : ⅟(2 : AF F) * (ratH F κ x ⬝ᵥ ratH F κ y) = algebraMap F (AF F) (2⁻¹ * (x ⬝ᵥ y)) := by
        rw [ratH_dot, invOf_mul_eq_iff_eq_mul_left, ← map_ofNat (algebraMap F (AF F)) 2, ← map_mul,
          mul_inv_cancel_left₀ two_ne_zero]
      simp only [coef, schr, h2, AddChar.map_add_eq_mul, hψ.2.2.1, mul_one, mul_assoc]
  have hs := summable_mul_of_summable_norm s₁ s₂
  let e : (κ → F) × (κ → F) ≃ (κ → F) × (κ → F) :=
    { toFun := fun p => (p.2 + p.1, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hs' := e.summable_iff.2 hs
  have hmain : thetaSum F Φ₁ * (starRingEnd ℂ) (thetaSum F Φ₂) =
      ∑' x : κ → F, ∑' ξ, Φ₁ (ratH F κ ξ + ratH F κ x) * (starRingEnd ℂ) (Φ₂ (ratH F κ ξ)) := by
    have e2 : (starRingEnd ℂ) (thetaSum F Φ₂) = ∑' ξ, (starRingEnd ℂ) (Φ₂ (ratH F κ ξ)) := Complex.conj_tsum _
    have e1 : thetaSum F Φ₁ = ∑' ξ, Φ₁ (ratH F κ ξ) := rfl
    rw [e1, e2, tsum_mul_tsum_of_summable_norm s₁ s₂, ← e.tsum_eq]
    refine hs'.tsum_prod.trans ?_
    simp only [← map_add]
    rfl
  calc ‖thetaSum F Φ₁‖ₑ * ‖thetaSum F Φ₂‖ₑ = ‖thetaSum F Φ₁ * (starRingEnd ℂ) (thetaSum F Φ₂)‖ₑ := by
        rw [enorm_mul, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
    _ ≤ ∑' x : κ → F, ENNReal.ofReal c * ∑' y : κ → F, ‖coef F ψ μ Φ₁ Φ₂ (ratH F κ x, ratH F κ y)‖ₑ := by
        rw [hmain]
        exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hx)
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
        rfl
