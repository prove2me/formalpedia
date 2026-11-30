-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.cth_mul_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:23:47.034434+00:00
-- url     : https://prove2.me/submissions/894c70bc-6e0c-4a2f-9557-8d3d8565ae3d

import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_6c.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CthMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem solution (v : σ) (n : ℕ) {F : MvPolynomial σ K} (hF : ∀ μ ∈ F.support, μ v = 0) (G : MvPolynomial σ K) :
    cth v n (F * G) = F * cth v n G := by
  classical
  ext μ
  rw [coeff_cth, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [coeff_cth]
  by_cases hF0 : MvPolynomial.coeff x.1 F = 0
  · simp [hF0]
  · have h1 : x.1 v = 0 := hF _ (MvPolynomial.mem_support_iff.2 hF0)
    have h2 : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← h2]
    simp only [Finsupp.add_apply, h1, zero_add]
    ring

