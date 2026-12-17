-- Prove2me | solution 1 for GlobalTheory.T.exists_kernelPart_order_prime_to_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:10:34.973823+00:00
-- url     : https://prove2.me/submissions/2985ce87-6dbe-41ef-acc5-fddd639e843d

import Mathlib
import Definitions.hex_87.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToP
import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToPStatement
import Theorems.hex_e0.hex_e8.Thm_GlobalTheory_AV_KerPart_exists_kerPow_not_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (A B : AbVar k) (f : A ⟶ B) (m : ℕ), 0 < m → ¬ p ∣ m → ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H) (i : ptOver k H ⟶ A.X), KerPow f m H i ∧ ¬ p ∣ Module.finrank k H := by
  first | exact @GlobalTheory.AV.KerPart.exists_kerPow_not_dvd | exact GlobalTheory.AV.KerPart.exists_kerPow_not_dvd | (intros; apply GlobalTheory.AV.KerPart.exists_kerPow_not_dvd <;> assumption)
end _root_.GlobalTheory.T
