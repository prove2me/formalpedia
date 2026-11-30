-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.sat_of_uIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:20.343152+00:00
-- url     : https://prove2.me/submissions/b116c8ab-81b3-4572-99ad-79d4d0f8ab94

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_76.hex_ca.Thm_Formalism_ExponentWindows_G_BR_alg_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {D : Type} [AddCommGroup D]
  [Module LL D] {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (lam : Fin r → D) (W : Submodule LL D)
    (U : Submodule O (Fin r → O))
    (hU : ∀ v : Fin r → O, v ∈ U ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ W) : Saturated ϖ U := by
  intro v hv
  rw [hU] at hv ⊢
  have h1 : ∑ k, algebraMap O LL ((ϖ • v) k) • lam k =
      algebraMap O LL (ϖ ^ 1) • ∑ k, algebraMap O LL (v k) • lam k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, pow_one]
  rw [h1] at hv
  exact (W.smul_mem_iff (alg_ne (LL := LL) hϖ 1)).1 hv
end Formalism.ExponentWindows.G.BR
