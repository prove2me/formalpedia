-- Prove2me | solution 1 for GlobalTheory.T.volume_fundamental_domain_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:34.925439+00:00
-- url     : https://prove2.me/submissions/81e57d0b-8da6-4d13-b54f-3d6020bc7c94

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitian
import Mathlib
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Theorems.hex_74.hex_50.Thm_GlobalTheory_volume_fundamentalDomain_eq_inv_det_of_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ) (Ef : LinearMap.BilinForm ℤ Λ) (Fd : Set (Fin g → ℂ)), Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.PosDef → (∀ a b : Λ, (Ef a b : ℝ) = ((a : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (b : Fin g → ℂ))).im) → Function.Bijective Ef → IsAddFundamentalDomain Λ Fd volume → volume Fd = ENNReal.ofReal (1 / Hm.det.re) := by
  first | exact @GlobalTheory.volume_fundamentalDomain_eq_inv_det_of_unimodular | exact GlobalTheory.volume_fundamentalDomain_eq_inv_det_of_unimodular | (intros; apply GlobalTheory.volume_fundamentalDomain_eq_inv_det_of_unimodular <;> assumption)
end _root_.GlobalTheory.T
