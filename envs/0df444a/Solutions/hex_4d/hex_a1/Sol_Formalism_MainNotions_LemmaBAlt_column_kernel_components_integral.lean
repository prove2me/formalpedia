-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.column_kernel_components_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:08:12.238138+00:00
-- url     : https://prove2.me/submissions/e4056666-1d5c-4936-bcc5-5ffd02af2cba

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Theorems.hex_68.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_KKc_eq
import Theorems.hex_ca.hex_cb.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_mem
import Theorems.hex_3f.hex_52.Thm_Formalism_MainNotions_LemmaBAlt_letG_int
import Theorems.hex_85.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_mem_intSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (z : ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (J : Finset (Fin k)) : InA (KKc p f (O := O) LL g z mu c J) := by
  rw [KKc_eq, ← mem_intSub]
  exact ZZ_mem _ p _ _ mu c (letG_int p f LL g hg) N le_rfl z J
end Formalism.MainNotions.LemmaBAlt
