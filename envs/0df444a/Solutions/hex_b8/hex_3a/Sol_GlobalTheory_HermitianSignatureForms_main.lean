-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:21.350273+00:00
-- url     : https://prove2.me/submissions/bb57b863-548b-42ca-a634-30ce5cfb8876

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_HermitianSignatureForms_bound_neg
import Theorems.hex_ad.hex_94.Thm_GlobalTheory_HermitianSignatureForms_bound_hyp
import Theorems.hex_2b.hex_96.Thm_GlobalTheory_HermitianSignatureForms_neg_definite_of_signature_zero
import Theorems.hex_c0.hex_30.Thm_GlobalTheory_HermitianSignatureForms_neg_definite_hyperplane_of_signature_one
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_HermitianSignatureForms_herm_eq
import Theorems.hex_8c.hex_5c.Thm_GlobalTheory_HermitianSignatureForms_sim_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.HermitianSignatureForms
theorem _root_.solution (p : ℕ) [Fact p.Prime] (G : HTGroup p) (hG : IsSimple G) (v : InfinitePlace G.F)
    (hv : sigPosH (G.gram_herm v) = 1) (β : G.Cˣ) (_hβ : sh G (β : G.C) = β)
    (hT : ∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ (β : G.C) z 1) (z : Fin G.n → ℂ)
    (hz : 0 < (star z ⬝ᵥ herm G v β *ᵥ z).re) :
    ∃ K : ℝ, ∀ y : grp G β, FixL G v β y z → ∀ (w : InfinitePlace G.F) (a b : Fin G.n),
      ‖G.psi w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b‖ ≤ K * √((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) : ℝ) := by
  obtain ⟨x, hx⟩ := hT
  have hpos : ∀ y : grp G β, (0 : ℝ) < ((y.1.2 : ℚ) : ℝ) := fun y => by exact_mod_cast y.2.2
  have hZ : ∀ w, IsUnit (G.psiR w x) := fun w => x.isUnit.map _
  have key : ∀ w : InfinitePlace G.F, ∃ K : ℝ, ∀ y : grp G β, FixL G v β y z → ∀ a b : Fin G.n,
      ‖G.psi w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b‖ ≤ K * √((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) : ℝ) := by
    intro w
    rcases G.sig w with ⟨h1, -⟩ | ⟨h0, -⟩
    · obtain ⟨v₀, hu⟩ := Fintype.card_eq_one_iff.1 hG.2
      have hwv : w = v := congrArg Subtype.val ((hu ⟨w, h1⟩).trans (hu ⟨v, hv⟩).symm)
      subst hwv
      obtain ⟨l, hl⟩ := neg_definite_hyperplane_of_signature_one (G.gram_herm w) (G.gram_det w) h1 _ (hZ w)
      rw [← herm_eq G w β x hx] at hl
      have hH : (herm G w β).IsHermitian := by
        rw [herm_eq G w β x hx]
        exact isHermitian_conjTranspose_mul_mul _ (G.gram_herm w)
      obtain ⟨K, hK⟩ := bound_hyp _ hH l hl z hz
      exact ⟨K, fun y hy => hK _ _ (hpos y) (sim_eq G w β y) hy⟩
    · have hl := neg_definite_of_signature_zero (G.gram_herm w) (G.gram_det w) h0 _ (hZ w)
      rw [← herm_eq G w β x hx] at hl
      obtain ⟨K, hK⟩ := bound_neg _ hl
      exact ⟨K, fun y _ => hK _ _ (hpos y).le (sim_eq G w β y)⟩
  choose K hK using key
  obtain ⟨M, hM⟩ := (Set.finite_range K).bddAbove
  exact ⟨M, fun y hy w a b => (hK w y hy a b).trans
    (mul_le_mul_of_nonneg_right (hM ⟨w, rfl⟩) (Real.sqrt_nonneg _))⟩
end GlobalTheory.HermitianSignatureForms
