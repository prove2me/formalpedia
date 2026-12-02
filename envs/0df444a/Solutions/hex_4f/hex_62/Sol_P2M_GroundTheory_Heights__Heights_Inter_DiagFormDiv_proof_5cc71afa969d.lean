-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_proof_5cc71afa969d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:10.91197+00:00
-- url     : https://prove2.me/submissions/ded99cd2-9bef-4d6d-8eab-f189b02df7f0

import Mathlib
import Definitions.hex_b0.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagFormDiv
import Definitions.hex_89.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartFormsRational
import Definitions.hex_f0.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PMobiusAlgIndep
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Theorems.hex_e2.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_fracPairs_div_c2105d6455a7
import Theorems.hex_8b.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_eval__mem_fracPairs_43863842029d
import Theorems.hex_29.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_aeval_scale_d6b95e793f4c
import Theorems.hex_3a.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_X_sub_X_dvd_ff015d939afd
import Theorems.hex_8d.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_prod_wblk_dd968f239759
import Theorems.hex_ef.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_wwCoord_eq_51b851e8e365
import Theorems.hex_fc.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_aeval_comp_eval__4158a7ce14c2
import Theorems.hex_ec.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_homog_monomial_63dfd050d1ea
import Theorems.hex_40.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_line_mem_fracPairs_f72824178f74
import Theorems.hex_ea.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_proof_97d006bd705e
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_13.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Inter_MobiusAlgIndep_proof_89ce1ff95f12
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalFormDivisor
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagFormDiv
theorem _root_.solution (hF : ChartFormsRational.Statement) : DiagFormDiv.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hS hG hD hx a ha α d hd hdΔ
  obtain ⟨i, hi⟩ := hx
  obtain ⟨l₀, k₀, k₁, hδ, hDet, hε, ⟨c₀, c₁, hc₀, hc₁, hc⟩, hκ⟩ := hF Ω ι ν κ E x B e φ δ hS hG hD i hi
  obtain ⟨hL, hind⟩ := MobiusAlgIndep.proof Ω Φ 2 a (φ k₁ (e 0)) (φ k₁ (e 1)) (φ k₀ (e 0)) (φ k₀ (e 1)) ha
    (fun h => hDet (by linear_combination -h))
  have hL' : ∀ j, T.lineVal e (φ k₀) (a j) ≠ 0 := hL
  have hx' : algebraMap Ω Φ (x i) ≠ 0 := (map_ne_zero _).2 hi
  have hδ' : algebraMap Ω Φ (δ l₀) ≠ 0 := (map_ne_zero _).2 hδ
  let F := chartFunField x i
  let f : F →+* Φ := (algebraMap Ω Φ).comp F.subtype
  let z : Fin 2 → Φ := fun j => T.lineVal e (φ k₁) (a j) / T.lineVal e (φ k₀) (a j)
  let zΔ : Fin 2 → Φ := fun _ => z 0

  have hindF : ∀ Q : MvPolynomial (Fin 2) F, eval₂ f z Q = 0 → Q = 0 := by
    intro Q hQ
    have h1 : aeval z (map F.subtype Q) = 0 := by
      rw [aeval_def, eval₂_map]
      exact hQ
    have h2 : map F.subtype Q = 0 :=
      algebraicIndependent_iff_injective_aeval.mp hind (h1.trans (map_zero _).symm)
    exact map_injective _ (fun u v h => Subtype.ext h) (h2.trans (map_zero _).symm)
  let xb : ι → F := fun j => ⟨x j / x i, Subfield.subset_closure ⟨j, rfl⟩⟩
  let ε : ν → F := fun l => ⟨δ l / δ l₀, hε l⟩
  let C₀ : κ → F := fun k => ⟨c₀ k, hc₀ k⟩
  let C₁ : κ → F := fun k => ⟨c₁ k, hc₁ k⟩

  have hev : ∀ (b₀ b₁ : Φ) (w : Fin 2 → Φ), T.lineVal e (φ k₀) b₀ ≠ 0 → T.lineVal e (φ k₀) b₁ ≠ 0 →
      w 0 = T.lineVal e (φ k₁) b₀ / T.lineVal e (φ k₀) b₀ →
      w 1 = T.lineVal e (φ k₁) b₁ / T.lineVal e (φ k₀) b₁ →
      aeval (T.wwCoord x δ e φ b₀ b₁) d = (∏ k, blockScale (algebraMap Ω Φ (x i)) (algebraMap Ω Φ (δ l₀))
        (T.lineVal e (φ k₀) b₀) (T.lineVal e (φ k₀) b₁) k ^ α k) * eval₂ f w (aeval (ratioPoly xb ε C₀ C₁) d) := by
    intro b₀ b₁ w h₀ h₁ hw₀ hw₁
    rw [wwCoord_eq x δ e φ F i l₀ k₀ k₁ hi hδ xb ε C₀ C₁ (fun _ => rfl) (fun _ => rfl) hc b₀ b₁ w h₀ h₁ hw₀ hw₁]
    exact (aeval_scale _ (fun p => eval₂ f w (ratioPoly xb ε C₀ C₁ p)) d α hd).trans (by rw [aeval_comp_eval₂])
  have hc1 := hev (a 0) (a 1) z (hL' 0) (hL' 1) rfl rfl
  have hcΔ := hev (a 0) (a 0) zΔ (hL' 0) (hL' 0) rfl rfl
  have hU : ∀ u₀ u₁ : Φ, u₀ ≠ 0 → u₁ ≠ 0 →
      (∏ k, blockScale (algebraMap Ω Φ (x i)) (algebraMap Ω Φ (δ l₀)) u₀ u₁ k ^ α k) ≠ 0 := by
    intro u₀ u₁ h₀ h₁
    refine Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ?_
    cases k <;> assumption
  have h0 : aeval (T.wwCoord x δ e φ (a 0) (a 0)) d = 0 := by
    by_contra h
    exact (DiagRAux.not_mem_ker_iff_aeval_ne _ d α hd).2 h hdΔ

  have hPΔ : eval₂ f zΔ (aeval (ratioPoly xb ε C₀ C₁) d) = 0 := by
    rw [hcΔ] at h0
    exact (mul_eq_zero.1 h0).resolve_left (hU _ _ (hL' 0) (hL' 0))
  have hP₀ : aeval (fun _ : Fin 2 => (X 0 : MvPolynomial (Fin 2) F)) (aeval (ratioPoly xb ε C₀ C₁) d) = 0 := by
    apply hindF
    rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁]
    simp only [coe_eval₂Hom, eval₂_X]
    exact hPΔ
  obtain ⟨G, hGP⟩ := X_sub_X_dvd (aeval (ratioPoly xb ε C₀ C₁) d)
  rw [hP₀, sub_zero] at hGP
  have hPz : eval₂ f z (aeval (ratioPoly xb ε C₀ C₁) d) = (z 1 - z 0) * eval₂ f z G := by
    rw [hGP]
    simp

  have htD : T.diagSec a * algebraMap Ω Φ (φ k₀ (e 0) * φ k₁ (e 1) - φ k₁ (e 0) * φ k₀ (e 1)) =
      (z 1 - z 0) * (T.lineVal e (φ k₀) (a 0) * T.lineVal e (φ k₀) (a 1)) := by
    have h0' := hL' 0
    have h1' := hL' 1
    simp only [z]
    field_simp
    simp only [T.diagSec, T.lineVal, map_sub, map_mul]
    ring
  have hκx : algebraMap Ω Φ ((φ k₀ (e 0) * φ k₁ (e 1) - φ k₁ (e 0) * φ k₀ (e 1)) * δ l₀ / x i ^ 3) *
      algebraMap Ω Φ (x i) ^ 3 =
      algebraMap Ω Φ (φ k₀ (e 0) * φ k₁ (e 1) - φ k₁ (e 0) * φ k₀ (e 1)) * algebraMap Ω Φ (δ l₀) := by
    rw [← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp

  have hsub : Subring.closure (Set.range fun j => x j / x i) ≤
      (fracPairs (T.wwCoord x δ e φ (a 0) (a 1)) (T.wwCoord x δ e φ (a 0) (a 0))).comap
        (RingHom.prod (algebraMap Ω Φ) (algebraMap Ω Φ)) := by
    rw [Subring.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Subring.mem_comap]
    refine ⟨Pi.single T.WBlk.base 1, X ⟨.base, j⟩, X ⟨.base, i⟩, exHomog_X _ _, exHomog_X _ _, ?_, ?_, ?_, ?_⟩
    · simpa [T.wwCoord] using hx'
    · simpa [T.wwCoord] using hx'
    · simp only [aeval_X, T.wwCoord, RingHom.prod_apply, map_div₀]
      field_simp
    · simp only [aeval_X, T.wwCoord, RingHom.prod_apply, map_div₀]
      field_simp
  have hFmem : ∀ y : F, (f y, f y) ∈ fracPairs (T.wwCoord x δ e φ (a 0) (a 1)) (T.wwCoord x δ e φ (a 0) (a 0)) := by
    intro y
    obtain ⟨p, hp, p', hp', hy⟩ := Subfield.mem_closure_iff.1 y.2
    have h1 := hsub hp
    have h2 := hsub hp'
    rw [Subring.mem_comap, RingHom.prod_apply] at h1 h2
    have hfy : f y = algebraMap Ω Φ p / algebraMap Ω Φ p' := by
      rw [← map_div₀, hy]
      rfl
    rw [hfy]
    by_cases hp0 : p' = 0
    · rw [hp0, map_zero, div_zero]
      exact zero_mem _
    · exact fracPairs_div h1 h2 ((map_ne_zero _).2 hp0)
  obtain ⟨hz0, hz1⟩ := line_mem_fracPairs x δ e φ k₀ k₁ (a 0) (a 1) (hL' 0) (hL' 1)
  have hzmem : ∀ j, (z j, zΔ j) ∈ fracPairs (T.wwCoord x δ e φ (a 0) (a 1)) (T.wwCoord x δ e φ (a 0) (a 0)) := by
    intro j
    fin_cases j
    exacts [hz0, hz1]
  have hGmem := eval₂_mem_fracPairs f hFmem z zΔ hzmem G
  have hκmem := hFmem ⟨_, hκ⟩
  obtain ⟨γ', r', q', hr', hq', -, hq'Δ, e', -⟩ := mul_mem hκmem hGmem
  have hfκ : f ⟨_, hκ⟩ = algebraMap Ω Φ ((φ k₀ (e 0) * φ k₁ (e 1) - φ k₁ (e 0) * φ k₀ (e 1)) * δ l₀ / x i ^ 3) :=
    rfl
  rw [Prod.fst_mul, hfκ] at e'

  have hs := exHomog_mul hq' (homog_monomial i l₀ k₀ 0 1 1 1)
  have hr := exHomog_mul hr' (homog_monomial i l₀ k₀ (α .base + 3) (α .det) (α .line0) (α .line1))
  refine ⟨_, _, _, _, hs, hr, ?_, ?_, ?_⟩
  · intro k
    cases k <;> simp only [Pi.add_apply, blockScale, T.wwDeg] <;> omega
  · rw [T.wwIdeal, DiagRAux.not_mem_ker_iff_aeval_ne _ _ _ hs]
    simp only [map_mul, aeval_X, T.wwCoord, pow_zero, pow_one, one_mul]
    exact mul_ne_zero hq'Δ (mul_ne_zero (mul_ne_zero hδ' (hL' 0)) (hL' 0))
  · rw [hc1, hPz]
    simp only [map_mul, map_pow, aeval_X, T.wwCoord, prod_wblk, blockScale, pow_zero, pow_one, one_mul]
    rw [e']
    linear_combination (-(algebraMap Ω Φ (x i) ^ α .base * algebraMap Ω Φ (δ l₀) ^ α .det *
        T.lineVal e (φ k₀) (a 0) ^ α .line0 * T.lineVal e (φ k₀) (a 1) ^ α .line1 * eval₂ f z G *
        aeval (T.wwCoord x δ e φ (a 0) (a 1)) q' * algebraMap Ω Φ (δ l₀))) * htD +
      (-(T.diagSec a * aeval (T.wwCoord x δ e φ (a 0) (a 1)) q' * eval₂ f z G *
        (algebraMap Ω Φ (x i) ^ α .base * algebraMap Ω Φ (δ l₀) ^ α .det *
        T.lineVal e (φ k₀) (a 0) ^ α .line0 * T.lineVal e (φ k₀) (a 1) ^ α .line1))) * hκx
end DiagFormDiv
end GroundTheory.Heights₂.Heights.Inter
