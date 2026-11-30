-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.exists_finite_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:49.55899+00:00
-- url     : https://prove2.me/submissions/1b822d3d-1cdf-41aa-8a62-1a0ef57572b6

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
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PowLocus
open GlobalTheory.AbLaw
namespace GlobalTheory.SS.PowLocus
theorem _root_.solution {k : Type} [Field k] {N₀ N : Over (Sp k)} [GrpObj N₀] [GrpObj N]
    [TopologicalSpace.NoetherianSpace N.left] (μ₀ : N₀ ⟶ N) [IsMonHom μ₀] [IsOpenImmersion μ₀.left]
    [IsClosedImmersion μ₀.left] :
    ∃ (J : Type) (_ : Finite J) (c : (𝟙_ (Over (Sp k)) ⟶ N) → J),
      ∀ x y, c x = c y → ∃ z : 𝟙_ (Over (Sp k)) ⟶ N₀, z ≫ μ₀ = x * y⁻¹ := by
  let pt : (𝟙_ (Over (Sp k))).left := IsLocalRing.closedPoint k
  have : IsReduced (𝟙_ (Over (Sp k))).left := inferInstanceAs (IsReduced (Sp k))
  have hsub : Subsingleton (𝟙_ (Over (Sp k))).left := inferInstanceAs (Subsingleton (Sp k))
  refine ⟨irreducibleComponents N.left, TopologicalSpace.NoetherianSpace.finite_irreducibleComponents,
    fun x => ⟨irreducibleComponent (x.left pt), irreducibleComponent_mem_irreducibleComponents _⟩,
    fun x y h => exists_lift μ₀ _ ?_⟩
  have h' : irreducibleComponent (x.left pt) = irreducibleComponent (y.left pt) := congrArg Subtype.val h
  let τ : N ⟶ N := 𝟙 N * (toUnit N ≫ y⁻¹)
  have hτ : ∀ w : 𝟙_ (Over (Sp k)) ⟶ N, w ≫ τ = w * y⁻¹ := fun w => by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (w ≫ toUnit N) (𝟙 _),
      Category.id_comp]
  have hcl : IsClopen (Set.range μ₀.left) :=
    ⟨μ₀.left.isClosedEmbedding.isClosed_range, μ₀.left.isOpenEmbedding.isOpen_range⟩
  have hpre : _root_.IsPreconnected (τ.left '' irreducibleComponent (x.left pt)) :=
    (isIrreducible_irreducibleComponent.isConnected.isPreconnected).image _
      τ.left.continuous.continuousOn
  have hs := hpre.subset_isClopen hcl ⟨τ.left (y.left pt), ⟨_, h' ▸ mem_irreducibleComponent, rfl⟩,
    ⟨(1 : 𝟙_ (Over (Sp k)) ⟶ N₀).left pt, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, hτ,
        mul_inv_cancel, MonObj.one_comp]⟩⟩
  rintro _ ⟨p, rfl⟩
  rw [hsub.elim p pt, ← hτ, Over.comp_left, Scheme.Hom.comp_apply]
  exact hs ⟨_, mem_irreducibleComponent, rfl⟩
end GlobalTheory.SS.PowLocus
