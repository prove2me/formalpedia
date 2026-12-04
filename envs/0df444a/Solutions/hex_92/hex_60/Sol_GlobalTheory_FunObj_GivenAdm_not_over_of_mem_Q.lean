-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.not_over_of_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:38:40.89526+00:00
-- url     : https://prove2.me/submissions/76bb02b5-993c-463a-9bca-b5cf36236348

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution (hL : L.Is μ₀) {t : T} {w : Pl D.host.E} (hw : w ∈ L.Q t) (i : Fin 2) :
    ((D.host.g i : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := fun h => by
  obtain ⟨⟨q, hq, hc, -, hne⟩, -⟩ := hL.Q_pl t w hw
  have h1 : ((q : ℕ) : 𝓞 D.host.E) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hc, ← nsmul_one]
    exact card_nsmul_eq_zero'
  obtain ⟨a, b, hab⟩ : IsCoprime ((q : ℕ) : 𝓞 D.host.E) ((D.host.g i : ℕ) : 𝓞 D.host.E) :=
    ((Nat.coprime_primes hq (D.host.g_prime i)).2 (hne i)).cast
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hab ▸ add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h)))
end GlobalTheory.FunObj.GivenAdm
