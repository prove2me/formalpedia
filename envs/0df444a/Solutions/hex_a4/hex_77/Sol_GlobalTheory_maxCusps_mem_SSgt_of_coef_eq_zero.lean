-- Prove2me | solution 1 for GlobalTheory.maxCusps_mem_SSgt_of_coef_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:23.463258+00:00
-- url     : https://prove2.me/submissions/9b9f5a84-4de6-4421-b62a-cd4a0b795a04

import Mathlib
import Definitions.hex_f7.hex_07.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsSt
import Definitions.hex_7d.hex_b8.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsPfA
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsPfB
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_1d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermitianMatrixRealizesCuspCoordsStatement
import Definitions.hex_53.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CuspFlowEqTorusActionStatement
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspMemCuspFormsOfKilledCoefZero
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_MaxCuspBwd_integral_eq_zero_of_coeffs
import Theorems.hex_60.hex_47.Thm_Formalism_L2_Pj_FJ_continuous_zAct
import Theorems.hex_54.hex_91.Thm_Formalism_L2_Pj_FJ_zAct_mem_dom
import Theorems.hex_c4.hex_82.Thm_Formalism_L2_Pj_FJ_zBas_skew
import Theorems.hex_c9.hex_45.Thm_Formalism_L2_Pj_QAt_maxCuspsA_periodic
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_T_cuspFlow_eq_torusAction
import Theorems.hex_eb.hex_b1.Thm_GlobalTheory_T_hermitian_matrix_realizes_cusp_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open GlobalTheory
open MeasureTheory Complex
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r ρ : ℕ) (X : Data E r), (∀ ξ, X.IsIso ξ → ∃ cu : CuspFD X ρ, ξ ∈ Submodule.span E (Set.range cu.e)) → (∀ cu : CuspFD X ρ, ∃ bs, IsZBasis X cu bs) → ∀ (la : Wt X.Ψ r), (∀ (cu : CuspFD X ρ) (β : Matrix (Fin ρ) (Fin ρ) E), β ∈ zGam X cu → ∀ γ ∈ X.Γ, (γ : Matrix (Fin r) (Fin r) E) = zMatE X cu.e β → X.χ la γ = 1) → ∀ (c : ℝ) (P : Frame X.Ψ r → ℂ), P ∈ X.SS la → (∀ (cu : CuspFD X ρ) (χ : Matrix (Fin ρ) (Fin ρ) E), IsExpoFD X cu χ → KilledFD X cu χ c → ∀ x ∈ X.dom, coefFn (zAct X cu) (phZ X cu χ) P x = 0) → P ∈ X.SSgt la c := by
  intro E _ _ _ r ρ X hcu hbas la hchi c P hP hK
  refine ⟨hP, fun ξ hξ ν hν x hx => ?_⟩
  obtain ⟨cu, hspan⟩ := hcu ξ hξ
  obtain ⟨η, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hspan
  have hb : IsZBasis X cu (zBas X cu) := Classical.epsilon_spec (hbas cu)
  obtain ⟨L, hflow, hph, hLint⟩ := GlobalTheory.T.cuspFlow_eq_torusAction E r ρ X cu hb η hξ.1
  have hη : η ≠ 0 := by
    rintro rfl
    exact hξ.2.2 (by simp)
  have hsec : X.IsSec la P := hP.1.1
  unfold Data.fj
  split_ifs with hfreq hdom
  · obtain ⟨-, hD, h0, h1⟩ := hdom.choose_spec
    simp only [hflow]
    refine MaxCuspBwd.integral_eq_zero_of_coeffs hD h0.ne' h1.ne L (fun u => P (zAct X cu u x))
      ?_ (maxCuspsA_periodic X cu hb la (hchi cu) P hsec x hx) (hLint la) ν hfreq fun m hm => ?_
    · exact hsec.1.continuousOn.comp_continuous (continuous_zAct X cu x)
        fun t => zAct_mem_dom X cu (zBas_skew X cu (hbas cu)) t x hx
    · obtain ⟨χ, hχ, hχm⟩ := GlobalTheory.T.hermitian_matrix_realizes_cusp_coords E r ρ X cu hb m
      have hνχ : ∀ τ : X.Ψ, (τ.1 (hq χ η)).re = ν τ := fun τ => by
        classical
        have h2 := hph χ hχ (Pi.single τ 1)
        simp only [hχm] at h2
        rw [hm] at h2
        simpa [Pi.single_apply] using h2.symm
      have h3 := hK cu χ ⟨hχ, fun k => ⟨m k, hχm k⟩⟩
        ⟨η, hη, hξ.1, by simpa only [hνχ] using hν⟩ x hx
      rw [show phZ X cu χ = fun k => (m k : ℝ) from funext hχm] at h3
      exact h3
  · rfl
  · rfl
end GlobalTheory
