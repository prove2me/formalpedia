-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.desc_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:41.854706+00:00
-- url     : https://prove2.me/submissions/92b327cf-5533-4ab2-8481-5c0b05b31b4b

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_a2.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_iff
import Theorems.hex_50.hex_2f.Thm_LateralTheory_E_LeafRelPf_desc_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution {m n : ℤ} (h : m + 1 = n) (α : Cochain A M m) (β : Cochain B M n) :
    mappingCone.descCochain φ α β h = 0 ↔ α = 0 ∧ β = 0 := by
  rw [← desc_zero φ M h, desc_eq_iff]
end LateralTheory.E.LeafRelPf
