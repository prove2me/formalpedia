-- Prove2me | solution 1 for GlobalTheory.PrismModel.isIntegers_padicComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:26:00.852356+00:00
-- url     : https://prove2.me/submissions/9962282d-efcf-47de-97fe-a60357eaea5d

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
namespace GlobalTheory.PrismModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] : IsIntegers 𝓞_ℂ_[p] ℂ_[p] := by
  have hI := PadicComplexInt.integers p
  refine ⟨hI.hom_inj, fun x => ?_⟩
  rw [PadicComplex.norm_eq_norm]
  constructor
  · rintro ⟨a, rfl⟩
    exact Valued.toNormedField.norm_le_one_iff.2 (hI.map_le_one a)
  · intro hx
    exact hI.exists_of_le_one (Valued.toNormedField.norm_le_one_iff.1 hx)
end GlobalTheory.PrismModel
