-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lkd_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:44.85424+00:00
-- url     : https://prove2.me/submissions/bfbe420e-b1c0-41bc-bba4-7b50c743f7ab

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (x : ↥(OL LL)) (hx : ¬ IsUnit x) :
    0 < P.v LL (algebraMap ↥(OL LL) ↥LL.1 x) := by
  have h0 : 0 ≤ P.v LL (algebraMap ↥(OL LL) ↥LL.1 x) := (P.v_O LL _).2 x.2
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    have hne : algebraMap ↥(OL LL) ↥LL.1 x ≠ 0 := by
      intro h'
      rw [h', AddValuation.map_zero] at h
      exact WithTop.zero_ne_top h
    have hinv : P.v LL (algebraMap ↥(OL LL) ↥LL.1 x)⁻¹ = 0 := by
      have h1 : P.v LL (algebraMap ↥(OL LL) ↥LL.1 x) + P.v LL (algebraMap ↥(OL LL) ↥LL.1 x)⁻¹ = 0 := by
        rw [← AddValuation.map_mul, mul_inv_cancel₀ hne, AddValuation.map_one]
      rw [← h, zero_add] at h1
      exact h1
    have hmem : (algebraMap ↥(OL LL) ↥LL.1 x)⁻¹ ∈ OL LL := (P.v_O LL _).1 (by rw [hinv])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
end Formalism.MainNotions.LiftingTheory
