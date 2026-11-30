-- Prove2me | solution 1 for GlobalTheory.FrobInt.exists_p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:32:36.714397+00:00
-- url     : https://prove2.me/submissions/5b8b9b8f-578f-4b85-aa0c-7cb400e1e579

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
variable {l : ℕ} [hl : Fact l.Prime] {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {p q : Type} [Fintype p] [Fintype q]
variable [CharP R l] [CharP K l] [PerfectRing R l] [PerfectRing K l]
omit [IsDomain R] [ValuationRing R]
namespace GlobalTheory.FrobInt
theorem _root_.solution {k : Type} [CommRing k] [CharP k l] [PerfectRing k l] (x : WittVector l k)
    (hx : x.coeff 0 = 0) : ∃ w, x = (l : WittVector l k) * w := by
  have := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x 1).2 (fun m hm => by
    obtain rfl : m = 0 := by omega
    exact hx)
  rw [pow_one, Ideal.mem_span_singleton] at this
  exact this
end GlobalTheory.FrobInt
