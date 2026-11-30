-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.torus_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:42.803652+00:00
-- url     : https://prove2.me/submissions/12e44ed8-ab68-447f-b790-54acf33a8904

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
theorem _root_.solution (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (n : ℕ) (hn : 1 ≤ n) :
    Finite {t : 𝟙_ (Over (Sp k)) ⟶ splitTorus (Sp k) X // t ^ n = 1} ∧
      Nat.card {t : 𝟙_ (Over (Sp k)) ⟶ splitTorus (Sp k) X // t ^ n = 1} ≤ n ^ Module.finrank ℤ X := by
  haveI : NeZero n := ⟨by omega⟩
  let b := Module.finBasis ℤ X
  let e₁ := splitTorusPointsEquiv (Sp k) X (𝟙_ (Over (Sp k)))
  let e₃ : Γ((𝟙_ (Over (Sp k))).left, ⊤)ˣ ≃* kˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  let f : {t : 𝟙_ (Over (Sp k)) ⟶ splitTorus (Sp k) X // t ^ n = 1} →
      (Fin (Module.finrank ℤ X) → rootsOfUnity n k) := fun t j =>
    ⟨e₃ (e₁ t.1 (Multiplicative.ofAdd (b j))), by
      rw [mem_rootsOfUnity, ← map_pow, ← MonoidHom.pow_apply, ← map_pow, t.2, map_one,
        MonoidHom.one_apply, map_one]⟩
  have hf : Function.Injective f := by
    intro s t h
    refine Subtype.ext (e₁.injective ?_)
    have : (MonoidHom.toAdditiveRight (e₁ s.1)).toIntLinearMap =
        (MonoidHom.toAdditiveRight (e₁ t.1)).toIntLinearMap :=
      b.ext fun j => congrArg Additive.ofMul (e₃.injective (congrArg Subtype.val (congrFun h j)))
    refine MonoidHom.ext fun x => ?_
    exact congrArg Additive.toMul (DFunLike.congr_fun this x)
  refine ⟨Finite.of_injective _ hf, (Nat.card_le_card_of_injective _ hf).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  exact Nat.pow_le_pow_left (by simpa using card_rootsOfUnity k n) _
end GlobalTheory.SS.PowLocus
