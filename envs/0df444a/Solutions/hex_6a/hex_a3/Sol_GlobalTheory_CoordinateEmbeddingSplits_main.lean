-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:36.037218+00:00
-- url     : https://prove2.me/submissions/1e1c3cd3-f3b5-43cf-bc2a-645386a9e654

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_7a.hex_cc.Thm_GlobalTheory_CoordinateEmbeddingSplits_Splits_fin
import Theorems.hex_a4.hex_7d.Thm_GlobalTheory_CoordinateEmbeddingSplits_continuous_of_mem
import Theorems.hex_0f.hex_a0.Thm_GlobalTheory_CoordinateEmbeddingSplits_star_mem_of_mem
import Theorems.hex_d1.hex_b5.Thm_GlobalTheory_CoordinateEmbeddingSplits_separates
import Theorems.hex_0d.hex_4a.Thm_GlobalTheory_CoordinateEmbeddingSplits_inv_mem_of_mem
import Theorems.hex_5a.hex_68.Thm_GlobalTheory_CoordinateEmbeddingSplits_splits_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), Continuous p) ∧
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), star p ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
    (∀ x y : infU E n, x ≠ y → ∃ p ∈ Algebra.adjoin ℂ (coeffs E n), p x ≠ p y) ∧
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), (fun x => p x⁻¹) ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
    ∀ p ∈ Algebra.adjoin ℂ (coeffs E n), ∃ (m : ℕ) (a b : Fin m → infU E n → ℂ),
      (∀ i, a i ∈ Algebra.adjoin ℂ (coeffs E n) ∧ b i ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
        ∀ x k : infU E n, p (x * k) = ∑ i, a i x * b i k :=
  ⟨continuous_of_mem, star_mem_of_mem, separates, inv_mem_of_mem, fun p hp => (splits_of_mem p hp).fin⟩
end GlobalTheory.CoordinateEmbeddingSplits
