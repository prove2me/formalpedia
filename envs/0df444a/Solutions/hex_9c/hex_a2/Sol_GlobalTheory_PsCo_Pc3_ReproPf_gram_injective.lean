-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.ReproPf.gram_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:34:19.301926+00:00
-- url     : https://prove2.me/submissions/a7a35f06-03a7-4097-b218-2f9975d04feb

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_PsCo_Pc3_ReproPf_star_evL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem solution (d : ℕ) : Function.Injective (gram ε d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  obtain ⟨P, hP, hgP⟩ := Submodule.mem_map.1 g.2
  obtain ⟨Q, hQ, hQk⟩ := star_evL ε P
  have hQm : evL ε Q ∈ Fd ε d :=
    Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2
      (hQ.trans ((mem_restrictTotalDegree _ _ _).1 hP)))
  have h0 := LinearMap.congr_fun hg ⟨evL ε Q, hQm⟩
  simp only [gram, LinearMap.mk₂_apply, LinearMap.zero_apply] at h0
  have hc : Continuous (g : KG ε → ℂ) := continuous_of_mem ε g.2
  have e1 : ∀ k, (g : KG ε → ℂ) k * evL ε Q k = ((‖(g : KG ε → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [← hQk, ← hgP, Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  simp_rw [e1, integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
  have hnn : 0 ≤ᵐ[muK ε] fun k => ‖(g : KG ε → ℂ) k‖ ^ 2 := Filter.Eventually.of_forall fun k => by positivity
  have hc2 : Continuous fun k => ‖(g : KG ε → ℂ) k‖ ^ 2 := hc.norm.pow 2
  have hint : Integrable (fun k => ‖(g : KG ε → ℂ) k‖ ^ 2) (muK ε) :=
    integrableOn_univ.1 (hc2.continuousOn.integrableOn_compact isCompact_univ)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  have hfun := (hc2.ae_eq_iff_eq (muK ε) continuous_const).1 hae
  ext k
  have h1 : ‖(g : KG ε → ℂ) k‖ ^ 2 = 0 := congrFun hfun k
  have h2 : (g : KG ε → ℂ) k = 0 := by simpa using h1
  simpa using h2
