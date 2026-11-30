-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.delPol_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:34.924111+00:00
-- url     : https://prove2.me/submissions/130d8f62-1126-41cf-8241-c3cb99b6947d

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_iff
import Theorems.hex_4a.hex_c1.Thm_P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
import Theorems.hex_68.hex_00.Thm_GlobalTheory_FlagPoly_WallDiv_prime_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {P : Pol ι N}
    (h : ∀ (τ : ι) (a b : Fin N), a < b → (X (τ, a) - X (τ, b) : Pol ι N) ∣ P) : delPol ι N ∣ P := by
  have e : delPol ι N = ∏ x : ι × Fin N × Fin N,
      (if x.2.1 < x.2.2 then X (x.1, x.2.1) - X (x.1, x.2.2) else 1 : Pol ι N) := by
    simp only [delPol, Fintype.prod_prod_type]
  rw [e]
  apply Fintype.prod_dvd_of_isRelPrime
  · rintro ⟨τ, a, b⟩ ⟨τ', a', b'⟩ hne
    simp only [Function.onFun]
    split_ifs with h1 h2
    · have hne1 : (τ, a) ≠ (τ, b) := by simp [h1.ne]
      rw [(prime_sub hne1).irreducible.isRelPrime_iff_not_dvd, sub_dvd_iff hne1]
      simp only [map_sub, rename_X]
      apply sub_ne_zero'
      simp only [Function.update_apply, id, ne_eq, Prod.mk.injEq] at hne ⊢
      grind
    · exact isRelPrime_one_right
    · exact isRelPrime_one_left
    · exact isRelPrime_one_left
  · rintro ⟨τ, a, b⟩
    simp only
    split_ifs with h1
    · exact h τ a b h1
    · exact one_dvd _
end GlobalTheory.FlagPoly.WallDiv
