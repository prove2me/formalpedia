-- Prove2me | solution 1 for ImpliedAmbiguity.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:01:26.113365+00:00
-- url     : https://prove2.me/submissions/fd92e37b-44b5-4ee2-8084-89e0442b15d6

import Mathlib
import Definitions.hex_17.hex_5c.Def_ImpliedAmbiguity_excessReturn
import Definitions.hex_b6.hex_27.Def_ImpliedAmbiguity_thetaBar
import Definitions.hex_9f.hex_ea.Def_ImpliedAmbiguity_vTheta
import Definitions.hex_e7.hex_4c.Def_ImpliedAmbiguity_sigmaMTheta
import Definitions.hex_99.hex_3f.Def_ImpliedAmbiguity_etaTheta

open Matrix

namespace ImpliedAmbiguity.Supplement

/-- Hara & Honda, *Implied Ambiguity: Mean-Variance Efficiency and Pricing Errors*, working
paper (October 9, 2018; published version Management Science 2022, doi:10.1287/mnsc.2021.4097),
Theorem 2 (Necessary conditions of an optimal portfolio), pp.18–19: let `Σ_R ∈ S^N_++`,
`µ ∈ R^N`, `R_f ∈ R`, `θ > 0`, `Σ_M ∈ S^N_+`, `η ≥ 0`, `x ∈ R^N` with `Σ_M ≤ Σ_R` and (8)
`x = (1/θ)(Σ_R + ηΣ_M)⁻¹(µ − R_f1)` (p.12). Then (14) `(µ − R_f1)ᵀx > 0`, (16) `θ < θ̄` with `θ̄`
as in (15), and, if `v^θ ≠ 0` ((17)), with `Σ^θ_M`, `η^θ` as in (18), (19):
(20) `ηΣ_M ≥ η^θΣ^θ_M` and (21) `η ≥ η^θ`.

**Formalization Note (correction).** As printed, (14) fails when `µ = R_f1` (then (8) gives
`x = 0`) and (16) fails whenever `v^θ = 0` (e.g. `N = 1`, `Σ_R = 1`, `Σ_M = 0`, `θ = 1`,
`µ − R_f = 1`, `x = 1`: (8) holds, `θ̄ = 1 = θ`). The proof (Appendix C, p.40) starts "Since
`v^θ ≠ 0`". This statement asserts (14) under `µ − R_f1 ≠ 0` and (16), (20), (21) under
`v^θ ≠ 0`; under the other hypotheses `v^θ ≠ 0` implies `µ − R_f1 ≠ 0`, and each added
hypothesis is necessary for its conclusion. `S^N_++` is `Matrix.PosDef`; the Loewner order
`A ≥ B` is `(A - B).PosSemidef` (p.10). `µ − R_f1` is `excessReturn μ Rf`; θ̄, v^θ, Σ^θ_M, η^θ are
the base mission's `thetaBar`, `vTheta`, `sigmaMTheta`, `etaTheta`. -/
theorem theorem_2_p2o_stage3 {N : ℕ} (SigmaR : Matrix (Fin N) (Fin N) ℝ) (hSigmaR : SigmaR.PosDef)
    (μ : Fin N → ℝ) (Rf : ℝ) (θ : ℝ) (hθ : 0 < θ)
    (SigmaM : Matrix (Fin N) (Fin N) ℝ) (hSigmaM : SigmaM.PosSemidef)
    (η : ℝ) (hη : 0 ≤ η) (x : Fin N → ℝ)
    (hMR : (SigmaR - SigmaM).PosSemidef)
    (h8 : x = (1 / θ) • ((SigmaR + η • SigmaM)⁻¹ *ᵥ excessReturn μ Rf)) :
    (excessReturn μ Rf ≠ 0 → 0 < excessReturn μ Rf ⬝ᵥ x) ∧
    (vTheta SigmaR (excessReturn μ Rf) x θ ≠ 0 →
      θ < thetaBar SigmaR (excessReturn μ Rf) x ∧
      (η • SigmaM - etaTheta SigmaR (excessReturn μ Rf) x θ •
        sigmaMTheta SigmaR (excessReturn μ Rf) x θ).PosSemidef ∧
      etaTheta SigmaR (excessReturn μ Rf) x θ ≤ η) := by
        classical
        generalize hc : excessReturn μ Rf = c at h8 ⊢
        have hsymm : ∀ (S : Matrix (Fin N) (Fin N) ℝ), S.IsHermitian → ∀ u w : Fin N → ℝ,
            u ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ u) := by
          intro S hS u w
          have hST : Sᵀ = S := by
            have := hS.eq
            rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hST, dotProduct_comm]
        have hRpos : ∀ u : Fin N → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (SigmaR *ᵥ u) := by
          intro u hu
          have := hSigmaR.dotProduct_mulVec_pos hu
          simpa using this
        have hMnn : ∀ u : Fin N → ℝ, 0 ≤ u ⬝ᵥ (SigmaM *ᵥ u) := by
          intro u; simpa using hSigmaM.dotProduct_mulVec_nonneg u
        have hRMnn : ∀ u : Fin N → ℝ, u ⬝ᵥ (SigmaM *ᵥ u) ≤ u ⬝ᵥ (SigmaR *ᵥ u) := by
          intro u
          have := hMR.dotProduct_mulVec_nonneg u
          simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
          linarith
        have hA : (SigmaR + η • SigmaM).PosDef := hSigmaR.add_posSemidef (hSigmaM.smul hη)
        have hAx : (SigmaR + η • SigmaM) *ᵥ x = (1/θ) • c := by
          rw [h8, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
        have hc' : c = θ • (SigmaR *ᵥ x) + (θ * η) • (SigmaM *ᵥ x) := by
          have : θ • ((SigmaR + η • SigmaM) *ᵥ x) = c := by
            rw [hAx, smul_smul, mul_one_div_cancel hθ.ne', one_smul]
          rw [← this, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul]
        have hcx : c ⬝ᵥ x = θ * (x ⬝ᵥ (SigmaR *ᵥ x)) + θ * η * (x ⬝ᵥ (SigmaM *ᵥ x)) := by
          rw [hc', add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            dotProduct_comm (SigmaR *ᵥ x), dotProduct_comm (SigmaM *ᵥ x)]
        refine ⟨?_, ?_⟩
        · intro hc0
          have hx0 : x ≠ 0 := by
            intro h
            apply hc0
            rw [hc', h]; simp
          have h1 := hRpos x hx0
          have h2 := hMnn x
          rw [hcx]
          have : 0 ≤ θ * η * (x ⬝ᵥ (SigmaM *ᵥ x)) := by positivity
          nlinarith [mul_pos hθ h1]
        · intro hv0
          unfold thetaBar etaTheta sigmaMTheta
          set v := vTheta SigmaR c x θ with hv
          have hRv : SigmaR *ᵥ v = η • (SigmaM *ᵥ x) := by
            rw [hv, vTheta, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSigmaR.isUnit),
              Matrix.one_mulVec, hc', smul_add, smul_smul, smul_smul, one_div_mul_cancel hθ.ne',
              one_smul, ← mul_assoc, one_div_mul_cancel hθ.ne', one_mul]
            abel
          set a := v ⬝ᵥ (SigmaM *ᵥ x) with ha
          set b := x ⬝ᵥ (SigmaM *ᵥ x) with hb
          have hs : v ⬝ᵥ (SigmaR *ᵥ v) = η * a := by rw [hRv, dotProduct_smul, smul_eq_mul]
          have hxRv : x ⬝ᵥ (SigmaR *ᵥ v) = η * b := by rw [hRv, dotProduct_smul, smul_eq_mul]
          have hspos : 0 < v ⬝ᵥ (SigmaR *ᵥ v) := hRpos v hv0
          have hexp := hMnn (v - η • x)
          have hxMv : x ⬝ᵥ (SigmaM *ᵥ v) = a := hsymm SigmaM hSigmaM.1 x v
          simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul] at hexp
          rw [hxMv] at hexp
          have hvv := hRMnn v
          have key : v ⬝ᵥ (SigmaR *ᵥ v) ≤ η^2 * b := by nlinarith
          have hb0 : 0 ≤ b := hMnn x
          have hηpos : 0 < η := by
            rcases hη.lt_or_eq with h | h
            · exact h
            · rw [← h] at key; nlinarith
          have hbpos : 0 < b := by
            rcases hb0.lt_or_eq with h | h
            · exact h
            · rw [← h] at key; nlinarith
          have hx0 : x ≠ 0 := by
            intro h
            have : b = 0 := by rw [hb, h]; simp
            linarith
          refine ⟨?_, ?_, ?_⟩
          · rw [lt_div_iff₀ (hRpos x hx0), hcx]
            nlinarith [mul_pos (mul_pos hθ hηpos) hbpos]
          · have hapos : 0 < η * a := hs ▸ hspos
            rw [hxRv, hs, hRv]
            have hcoef : (η * a / (η * b)) • ((1 / (η * a)) •
                vecMulVec (η • (SigmaM *ᵥ x)) (η • (SigmaM *ᵥ x)))
                = (η / b) • vecMulVec (SigmaM *ᵥ x) (SigmaM *ᵥ x) := by
              rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, smul_smul]
              congr 1
              have ha0 : a ≠ 0 := by
                intro h; rw [h, mul_zero] at hapos; exact lt_irrefl _ hapos
              field_simp
            rw [hcoef]
            have hW : (vecMulVec (SigmaM *ᵥ x) (SigmaM *ᵥ x)).PosSemidef := by
              have := posSemidef_vecMulVec_self_star (SigmaM *ᵥ x)
              simpa using this
            apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            · exact (hSigmaM.smul hη).isHermitian.sub
                (hW.smul (by positivity : (0:ℝ) ≤ η / b)).isHermitian
            · intro z
              simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
                dotProduct_sub, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
              have hcs := hMnn (z - ((z ⬝ᵥ (SigmaM *ᵥ x)) / b) • x)
              simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
                dotProduct_smul, smul_dotProduct, smul_eq_mul] at hcs
              rw [hsymm SigmaM hSigmaM.1 x z] at hcs
              rw [dotProduct_comm (SigmaM *ᵥ x) z]
              rw [← hb] at hcs
              have hpb : z ⬝ᵥ (SigmaM *ᵥ x) / b * b = z ⬝ᵥ (SigmaM *ᵥ x) :=
                div_mul_cancel₀ _ hbpos.ne'
              rw [hpb, sub_self, mul_zero, sub_zero] at hcs
              have e : η * (z ⬝ᵥ (SigmaM *ᵥ z)) - η / b * (z ⬝ᵥ (SigmaM *ᵥ x) * z ⬝ᵥ (SigmaM *ᵥ x))
                  = η * (z ⬝ᵥ (SigmaM *ᵥ z) - z ⬝ᵥ (SigmaM *ᵥ x) / b * z ⬝ᵥ (SigmaM *ᵥ x)) := by ring
              rw [e]
              exact mul_nonneg hη hcs
          · rw [hxRv, div_le_iff₀ (by positivity)]
            nlinarith

end ImpliedAmbiguity.Supplement

theorem solution : type_of% @ImpliedAmbiguity.Supplement.theorem_2_p2o_stage3 := @ImpliedAmbiguity.Supplement.theorem_2_p2o_stage3
