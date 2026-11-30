-- Prove2me | solution 1 for GlobalTheory.UnivPairing.weilIs_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:46.223514+00:00
-- url     : https://prove2.me/submissions/aa277d47-ffb2-46a3-9790-ff6c92988f60

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnivPairing
namespace GlobalTheory.UnivPairing
theorem _root_.solution (hW : WeilSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) (k : ℕ)
    {T : Over S} (x y : T ⟶ P.A) (hx : x ^ k = 1) (hy : y ^ k = 1) (c : Γ(T.left, ⊤)ˣ)
    (hc : WeilIs P.A P.L k x y c) : c ^ k = 1 := by
  obtain ⟨hex, hmul, -, -⟩ := hW S P k T
  obtain ⟨c₁, hc₁, hu⟩ := hex 1 y (one_pow k) hy
  have h₂ := hmul 1 1 y c₁ c₁ hc₁ hc₁
  rw [_root_.mul_one] at h₂
  obtain rfl : c₁ = 1 := mul_eq_left.1 (hu _ h₂)
  have hpow : ∀ j : ℕ, WeilIs P.A P.L k (x ^ j) y (c ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero]; exact hc₁
    | succ j ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ _ _ ih hc
  have h := hpow k
  rw [hx] at h
  exact hu _ h
end GlobalTheory.UnivPairing
