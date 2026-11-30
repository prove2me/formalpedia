-- Prove2me | solution 1 for CompanionTheory.CapEig.capelli_coefficient_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:22.060133+00:00
-- url     : https://prove2.me/submissions/89eb54ca-528a-4f4a-9cf5-7f7af03ddd5a

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_6e.hex_1e.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefBoundUniform
import Definitions.hex_9f.hex_14.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefCC
import Theorems.hex_db.hex_01.Thm_CompanionTheory_CapEig_rw_cf
import Theorems.hex_10.hex_94.Thm_CompanionTheory_CapEig_lw_cf
import Theorems.hex_cc.hex_86.Thm_CompanionTheory_CapEig_capelli_coefficient_smooth
import Theorems.hex_e1.hex_36.Thm_CompanionTheory_D_Upq_Sm_GoodSub_words
import Theorems.hex_ee.hex_45.Thm_CompanionTheory_D_Upq_Sm_coef_bound_uniform
import Theorems.hex_09.hex_bc.Thm_CompanionTheory_D_Upq_Sm_conj_facts
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie
import Theorems.hex_b0.hex_c1.Thm_CompanionTheory_D_Upq_Sm_repOn_of_conj
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.CapEig
open CompanionTheory.D.Upq.Sm Formalism.FourierDecayAlt CompanionTheory.LimBd.Main
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CompanionTheory.CapEig
theorem _root_.solution : CoefCC := by
  intro hK k r ε A h hD μ φ E _ _ x₀ m hφ hgap
  have hsm := capelli_coefficient_smooth hK k r ε μ φ E x₀ hφ
  obtain ⟨H, _, _, _, σ, v, w, hμ, hσ, hv, hw, he⟩ := hφ
  obtain ⟨P, ⟨⟨hP, hPJ⟩, -⟩, -, -, ⟨⟨h1, hm⟩, hiso, -⟩, -⟩ := id hσ
  obtain ⟨hc1, -⟩ := conj_facts hP hPJ
  have hG : PI.IsMatGroup (B.GV k r) := PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group k r
  have hrep : RepOn (B.GV k r) σ := repOn_of_conj hP hPJ h1 hm
  have hiso' : ∀ g ∈ B.GV k r, ∀ v, ‖σ g v‖ = ‖v‖ := fun g hg v => by
    obtain ⟨b, hb, rfl⟩ := hc1 g hg
    exact hiso b hb v
  have good : ∀ {x : H}, PI.UpqRep.IsKFinHpk (k := k) (r := r) σ x → IsSm (B.GV k r) σ x ∧
      ∃ (T' : Submodule ℂ H) (C : ℝ), GoodSub (B.GV k r)
        (B.GV k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set _)) σ T' ∧ 0 ≤ C ∧
        ∀ W : List (B.Mat k r), LieW (B.GV k r) W → (∀ X ∈ W, ‖X‖ ≤ 1) → W.length ≤ m →
          dsW σ W x ∈ T' ∧ ‖dsW σ W x‖ ≤ C := by
    rintro x ⟨S, hS, hxS, hSK⟩
    have hT : GoodSub (B.GV k r) (B.GV k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set _))
        σ S := ⟨hS, fun v hv => hK k r ε μ H σ hμ hσ v ⟨S, hS, hv, hSK⟩, hSK⟩
    exact ⟨hT.sm x hxS, hT.words hG hrep inter_subset_left hxS m⟩
  obtain ⟨hvs, Tv, Cv, hTv, hCv, hWv⟩ := good hv
  obtain ⟨hws, Tw, Cw, hTw, hCw, hWw⟩ := good hw
  have := hTv.fin
  have := hTw.fin
  have hkf : ∀ a ∈ Tv ⊔ Tw, PI.UpqRep.IsKFinHpk (k := k) (r := r) σ a := by
    intro a ha
    refine ⟨Tv ⊔ Tw, inferInstance, ha, fun g hg x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hTv.stab g hg y hy) (hTw.stab g hg z hz)
  obtain ⟨C', hC', hb⟩ := coef_bound_uniform (G := B.GV k r) (σ := σ) (T := Tv ⊔ Tw)
    (ρ := fun g => (B.gN g ^ A)⁻¹) (fun g _ => inv_nonneg.2 (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    (fun a ha b hb => by
      obtain ⟨C, hd⟩ := hD μ H σ hμ hσ hgap b a (hkf b hb) (hkf a ha)
      refine ⟨C, fun g hg => ?_⟩
      have hp : 0 < B.gN g ^ A := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hg)) A
      rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact hd g hg)
  refine ⟨C' * Cw * Cv * ‖x₀‖, fun g₀ hg₀ => ?_, fun u v' hu hv' huv g hg => ?_⟩
  · obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hsm g₀ hg₀
    exact ⟨U, F, hU, hgU, hF.of_le (by exact_mod_cast le_top), hfF⟩
  · have hlie : ∀ W : List (B.Mat k r), (∀ X ∈ W, B.unitLie k r X) →
        LieW (B.GV k r) W ∧ ∀ X ∈ W, ‖X‖ ≤ 1 := fun W hW =>
      ⟨fun X hX t => ex_mem_of_lie (hW X hX).1 t,
        fun X hX => (Matrix.norm_le_iff zero_le_one).2 (hW X hX).2⟩
    obtain ⟨hu1, hu2⟩ := hWw u (hlie u hu).1 (hlie u hu).2 (by omega)
    obtain ⟨hv1, hv2⟩ := hWv v' (hlie v' hv').1 (hlie v' hv').2 (by omega)
    have e : B.dLR u v' (fun g => φ g • x₀) g = cf σ x₀ (dsW σ u w) (dsW σ v' v) g :=
      lw_cf hrep hiso' x₀ hws _ (rw_cf hrep x₀ w hvs (fun g hg => by rw [he g hg]; rfl) (hlie v' hv').1)
        (hlie u hu).1 g hg
    rw [e, cf, norm_smul]
    have hp : 0 < B.gN g ^ A := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hg)) A
    have h2 := hb _ (Submodule.mem_sup_right hu1) _ (Submodule.mem_sup_left hv1) g hg
    have h5 : 0 ≤ (B.gN g ^ A)⁻¹ := inv_nonneg.2 hp.le
    calc _ ≤ B.gN g ^ A * (C' * Cw * Cv * (B.gN g ^ A)⁻¹ * ‖x₀‖) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = (B.gN g ^ A * (B.gN g ^ A)⁻¹) * (C' * Cw * Cv * ‖x₀‖) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', one_mul]
end CompanionTheory.CapEig
