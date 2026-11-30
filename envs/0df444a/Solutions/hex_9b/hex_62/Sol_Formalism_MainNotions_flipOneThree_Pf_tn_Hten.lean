-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tn_Hten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:04.054362+00:00
-- url     : https://prove2.me/submissions/f13d5a3b-da9f-4882-99cb-70e71ff223ca

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_5e.hex_f8.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_zero_weight_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ} (TT : Finset (Fin n'))
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (Λ : Fin n' → Submodule O (Fin (m + 1) → Kf)) (hΛ : ∀ s, IsLattice O (Λ s)) :
    Hten O lam0 Λ = Hten O (topW TT lam0) Λ * Hten O (othW TT lam0) Λ :=
  tn_family TT lam0 (fun s lam => H0 O m lam (Λ s)) fun s F => invariant_sections_zero_weight_iff m (Λ s) (hΛ s) F
end Formalism.MainNotions.flipOneThree.Pf
