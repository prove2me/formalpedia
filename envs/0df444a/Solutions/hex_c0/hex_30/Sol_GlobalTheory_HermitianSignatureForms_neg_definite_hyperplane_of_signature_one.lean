-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.neg_definite_hyperplane_of_signature_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:36.392034+00:00
-- url     : https://prove2.me/submissions/a3923586-a132-4921-89c6-43a6156c0a3d

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
import Theorems.hex_72.hex_69.Thm_GlobalTheory_HermitianSignatureForms_exists_diag
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_HermitianSignatureForms_eig_ne
import Theorems.hex_c9.hex_ec.Thm_GlobalTheory_HermitianSignatureForms_sum_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}
namespace GlobalTheory.HermitianSignatureForms
theorem _root_.solution {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) (hd : h.det ≠ 0)
    (hs : sigPosH hh = 1) (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : IsUnit Z) :
    ∃ l : Fin n → ℂ, ∀ x, x ≠ 0 → l ⬝ᵥ x = 0 → (S (Zᴴ * h * Z) x x).re < 0 := by
  obtain ⟨P, hP, e⟩ := exists_diag hh Z hZ
  obtain ⟨⟨i₀, hi₀⟩, hu⟩ := Fintype.card_eq_one_iff.1 hs
  refine ⟨P i₀, fun x hx hl => ?_⟩
  rw [e]
  refine sum_neg _ _ (fun h0 => hx (hP x h0)) fun i hi => ?_
  refine lt_of_le_of_ne (not_lt.1 fun hi' => hi ?_) (eig_ne hh hd i)
  have : i = i₀ := congrArg Subtype.val (hu ⟨i, hi'⟩)
  rw [this]
  exact hl
end GlobalTheory.HermitianSignatureForms
