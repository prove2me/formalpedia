-- Prove2me | solution 1 for GlobalTheory.ChiGrid.rPr_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:22.019076+00:00
-- url     : https://prove2.me/submissions/d7907d1d-51b6-4bce-8db5-20dc11c3a197

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec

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
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
namespace GlobalTheory.ChiGrid
theorem _root_.solution : (Formalism.MainNotions.rPrAv D).Prime ∧ ¬ Formalism.MainNotions.rPrAv D ∣
    LevelStarExponents.condE D * (D.host.pde - 1) * (D.host.pde' - 1) * Ideal.absNorm D.host.ccK := by
  have h1 : LevelStarExponents.condE D ≠ 0 := by
    have := D.host.qd_big
    unfold LevelStarExponents.condE
    exact mul_ne_zero (mul_ne_zero D.host.QS_pos.ne' (by omega)) (by omega)
  have h2 := D.host.pde_prime.two_le
  have h3 := D.host.pde'_prime.two_le
  have h4 : Ideal.absNorm D.host.ccK ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 D.host.ccK_ne_bot
  have h5 : LevelStarExponents.condE D * (D.host.pde - 1) * (D.host.pde' - 1) * Ideal.absNorm D.host.ccK ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (by omega)) (by omega)) h4
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes
    (LevelStarExponents.condE D * (D.host.pde - 1) * (D.host.pde' - 1) * Ideal.absNorm D.host.ccK + 1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ _}) ⟨p, hp', fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h5) h; omega⟩
end GlobalTheory.ChiGrid
