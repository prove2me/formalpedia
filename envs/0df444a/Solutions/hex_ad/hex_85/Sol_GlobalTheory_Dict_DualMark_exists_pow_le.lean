-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.exists_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:05.359412+00:00
-- url     : https://prove2.me/submissions/37cda79c-949a-4475-b58d-db2a884fb65a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
variable {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P} {C : LinearMap.BilinForm ℤ A}
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution (J K : Ideal R) [IsNoetherianRing R] [Finite (R ⧸ K)] :
    ∃ (t : R) (j : ℕ), t - 1 ∈ J ∧ ∀ a ∈ J ^ j, t * a ∈ K := by
  haveI : IsArtinian R (R ⧸ K) := isArtinian_of_finite
  let f : ℕ →o (Submodule R (R ⧸ K))ᵒᵈ :=
    ⟨fun j => OrderDual.toDual (J ^ j • ⊤), fun i j h =>
      Submodule.smul_mono_left (Ideal.pow_le_pow_right h)⟩
  obtain ⟨j, hj⟩ := IsArtinian.monotone_stabilizes f
  have h1 : (J ^ j • ⊤ : Submodule R (R ⧸ K)) = J ^ (j + 1) • ⊤ := hj (j + 1) (Nat.le_succ j)
  obtain ⟨t, ht, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J
    (J ^ j • ⊤ : Submodule R (R ⧸ K)) (IsNoetherian.noetherian _) (by
      rw [← Submodule.mul_smul, ← pow_succ', ← h1])
  refine ⟨t, j, ht, fun a ha => ?_⟩
  have := h (a • 1) (Submodule.smul_mem_smul ha trivial)
  rwa [← mul_smul, Algebra.smul_def, _root_.mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
end GlobalTheory.Dict.DualMark
