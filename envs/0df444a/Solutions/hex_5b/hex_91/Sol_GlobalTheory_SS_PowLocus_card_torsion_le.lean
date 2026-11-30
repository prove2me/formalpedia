-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.card_torsion_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:41.091148+00:00
-- url     : https://prove2.me/submissions/3bcbac76-a0fc-44f3-a218-a5e3d8afb9f4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_66.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuasiAffineSubgroupContainingTorusEqTorusStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_d1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionPullbackPowerLocusLe
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PowLocus
open GlobalTheory.AbLaw
namespace GlobalTheory.SS.PowLocus
theorem _root_.solution {Γ T J : Type} [Group Γ] [Group T] [Finite J] (hΓ : ∀ a b : Γ, Commute a b)
    (i : T →* Γ) (hi : Function.Injective i) (P : Γ → Prop) (c : {x // P x} → J)
    (hc : ∀ x y, c x = c y → ∃ t, i t = x.1 * y.1⁻¹) (n : ℕ) [Finite {t : T // t ^ n = 1}] :
    Finite {x : Γ // P x ∧ x ^ n = 1} ∧
      Nat.card {x : Γ // P x ∧ x ^ n = 1} ≤ Nat.card J * Nat.card {t : T // t ^ n = 1} := by
  rcases isEmpty_or_nonempty {x : Γ // P x ∧ x ^ n = 1} with h | h
  · exact ⟨inferInstance, by simp⟩
  let d : {x : Γ // P x ∧ x ^ n = 1} → J := fun x => c ⟨x.1, x.2.1⟩
  have h1 : ∀ x : {x : Γ // P x ∧ x ^ n = 1}, ∃ t : {t : T // t ^ n = 1},
      i t.1 = x.1 * (Function.invFun d (d x)).1⁻¹ := by
    intro x
    have e : d (Function.invFun d (d x)) = d x := Function.invFun_eq ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := hc _ _ e.symm
    refine ⟨⟨t, hi ?_⟩, ht⟩
    rw [map_pow, ht, map_one, (hΓ _ _).mul_pow, inv_pow]
    change x.1 ^ n * ((Function.invFun d (d x)).1 ^ n)⁻¹ = 1
    rw [x.2.2, (Function.invFun d (d x)).2.2, inv_one, _root_.mul_one]
  choose τ hτ using h1
  have hinj : Function.Injective fun x => (d x, τ x) := by
    intro x y hxy
    have e1 : d x = d y := congrArg Prod.fst hxy
    have e2 : τ x = τ y := congrArg Prod.snd hxy
    have e3 := hτ x
    rw [e1, e2, hτ y] at e3
    exact Subtype.ext (mul_right_cancel e3).symm
  exact ⟨Finite.of_injective _ hinj, (Nat.card_le_card_of_injective _ hinj).trans (Nat.card_prod _ _).le⟩
end GlobalTheory.SS.PowLocus
