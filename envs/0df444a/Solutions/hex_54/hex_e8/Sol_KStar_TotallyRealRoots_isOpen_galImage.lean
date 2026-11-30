-- Prove2me | solution 1 for KStar.TotallyRealRoots.isOpen_galImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:49.09193+00:00
-- url     : https://prove2.me/submissions/267c3a66-6d28-43da-9bbc-4f318b7d6308

import Definitions.hex_8a.hex_bd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDegree
import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
import Theorems.hex_e1.hex_c2.Thm_KStar_TotallyRealRoots_totient_le_finrank_mul
import Theorems.hex_c1.hex_13.Thm_KStar_TotallyRealRoots_finiteIndex_of_index_map_le
import Theorems.hex_d5.hex_a7.Thm_KStar_TotallyRealRoots_card_map_redPow_galImage
import Theorems.hex_89.hex_46.Thm_KStar_TotallyRealRoots_isClosed_galImage
import Theorems.hex_ef.hex_1d.Thm_KStar_TotallyRealRoots_isOpen_iff_isClosed_finiteIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]
private theorem go_finiteDimensional_adjoinRoots {m : ℕ} (hm : 0 < m) :
    FiniteDimensional E (adjoinRoots E m) := by
  classical
  have hfin : {ζ : AlgebraicClosure E | ζ ^ m = 1}.Finite := by
    refine (Polynomial.nthRoots m (1 : AlgebraicClosure E)).toFinset.finite_toSet.subset ?_
    intro ζ hζ
    simpa [Polynomial.mem_nthRoots hm] using hζ
  have : Finite {ζ : AlgebraicClosure E | ζ ^ m = 1} := hfin.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]
namespace KStar.TotallyRealRoots
theorem _root_.solution [NumberField E] : IsOpen (galImage l E : Set ℤ_[l]ˣ) := by
  rw [isOpen_iff_isClosed_finiteIndex]
  refine ⟨isClosed_galImage,
    finiteIndex_of_index_map_le isClosed_galImage (B := Module.finrank ℚ E) fun n => ?_⟩
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hN : 0 < l ^ n := pow_pos hl.pos n
  haveI : FiniteDimensional E (adjoinRoots E (l ^ n)) := go_finiteDimensional_adjoinRoots hN
  have hcard := Subgroup.index_mul_card ((galImage l E).map (redPow l n))
  rw [card_map_redPow_galImage, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
  have htot := totient_le_finrank_mul (l := l) (E := E) n
  have hpos : 0 < Module.finrank E (adjoinRoots E (l ^ n)) := Module.finrank_pos
  rw [← hcard] at htot
  exact Nat.le_of_mul_le_mul_right htot hpos
end KStar.TotallyRealRoots
