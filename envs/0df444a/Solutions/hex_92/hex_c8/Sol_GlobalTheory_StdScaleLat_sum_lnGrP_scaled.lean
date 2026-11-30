-- Prove2me | solution 1 for GlobalTheory.StdScaleLat.sum_lnGrP_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:26:06.141181+00:00
-- url     : https://prove2.me/submissions/5f035f06-7765-4a4e-9b18-1b2b90bfb2fa

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum
import Theorems.hex_99.hex_51.Thm_GlobalTheory_StdScaleLat_lnGrP_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat
namespace GlobalTheory.StdScaleLat
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (D : ℕ), 0 < D → ∑ᶠ j : K →+* ℂ_[p], ∑ k : Fin g, lnGrP p j (Submodule.span (𝓞 K) (Set.range fun i : Fin g => (D : K) • (Pi.single i 1 : Fin g → K))) k = g * Module.finrank ℚ K * ((padicValNat p D : ℝ) * Real.log p) := by
  intro K _ _ g p _ D hD
  simp_rw [lnGrP_scaled K g p D hD]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring
end GlobalTheory.StdScaleLat
