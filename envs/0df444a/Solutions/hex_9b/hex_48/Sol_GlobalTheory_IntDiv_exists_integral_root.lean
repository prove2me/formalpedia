-- Prove2me | solution 1 for GlobalTheory.IntDiv.exists_integral_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:46.523947+00:00
-- url     : https://prove2.me/submissions/edfe0443-b829-420b-89a4-0c1af4c68697

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionApplyEqOfIsAlgClosed
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfFlatFibresDvr
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Theorems.hex_9d.hex_77.Thm_GlobalTheory_IntDiv_comp_mulA
import Theorems.hex_5f.hex_30.Thm_GlobalTheory_IntDiv_points_of_unifPre
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_59.hex_3d.Thm_GlobalTheory_TorsionLift_ptsEquiv_left
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.IntDiv
namespace GlobalTheory.IntDiv
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (a : u.PtC) (k : ℕ), 1 ≤ k → u.Int a → ∃ a' : u.PtC, u.Int a' ∧ a' ^ k = a := by
  intro hL o Ω _ _ _ _ S ρ p _ y₀ u a k hk ⟨c, hc, hca⟩
  have := u.semi.smooth
  have := u.semi.separated
  have := u.semi.quasiCompact
  have := u.semi.geomConnected
  obtain ⟨c', hc'⟩ := exists_root u.G k (fun K _ _ t => points_of_unifPre hL.1.mulN u.U.toUnifPre hk t)
    (OO p) (PadicAlgCl p) c
  have h₁ : c' ≫ u.G.hom = c ≫ u.G.hom := by rw [← hc', Category.assoc, Over.w]
  let e := TorsionLift.ptsEquiv (jK u.V) u.G (TFK (R := u.V) (PadicAlgCl p)) _ rfl
  have he : ∀ x : u.PtC, (e x).left = u.toG x := fun x => TorsionLift.ptsEquiv_left _ _ _ _ _ x
  let x' : Over.mk ((TFK (R := u.V) (PadicAlgCl p)).hom ≫ jK u.V) ⟶ u.G :=
    Over.homMk (gPt p ≫ c') (by
      rw [Category.assoc, h₁, ← Category.assoc, hca, ← he]
      exact Over.w (e a))
  refine ⟨e.symm x', ⟨c', h₁.trans hc, ?_⟩, e.injective ?_⟩
  · rw [← he, e.apply_symm_apply]; rfl
  · rw [map_pow, e.apply_symm_apply, ← comp_mulA]
    refine Over.OverMorphism.ext ?_
    rw [he, ← hca, ← hc']
    exact Category.assoc _ _ _
end GlobalTheory.IntDiv
