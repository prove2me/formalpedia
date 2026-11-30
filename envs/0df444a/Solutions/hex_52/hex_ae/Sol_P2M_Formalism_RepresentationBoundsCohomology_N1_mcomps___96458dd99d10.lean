-- Prove2me | solution 1 for P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:46:15.902813+00:00
-- url     : https://prove2.me/submissions/eed12eae-b796-4190-8b43-7976460e328e

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (hℓ : 0 < ℓ) {n : D'} (hn : n ∈ N'') : MComps ε Φ N'' ℓ (Φ n) := by
  refine ⟨fun i => if (i : ℕ) = 0 then n else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hn
    · exact N''.zero_mem
  · rw [Fintype.sum_eq_single ⟨0, hℓ⟩]
    · simp
    · intro i hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
end Formalism.RepresentationBoundsCohomology.N1
