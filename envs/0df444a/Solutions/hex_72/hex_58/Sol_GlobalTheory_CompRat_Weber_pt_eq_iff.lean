-- Prove2me | solution 1 for GlobalTheory.CompRat.Weber.pt_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:58.846979+00:00
-- url     : https://prove2.me/submissions/5c831aa4-c495-46da-b506-0abbcbb975f5

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Theorems.hex_47.hex_41.Thm_GlobalTheory_CompRat_Weber_exists_wC_iff
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_CompRat_Weber_ex_add
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Weber
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass Filter Topology PeriodPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} (C : Curve H)
namespace GlobalTheory.CompRat.Weber
theorem _root_.solution (z z' : ℂ) : C.pt z = C.pt z' ↔ ∃ s, z - z' = wC H s := by
  have i : Fin C.P.g := ⟨0, by rw [C.g_eq]; omega⟩
  have e := ex_add C (z - z') z'
  rw [sub_add_cancel] at e
  rw [exists_wC_iff]
  constructor
  · intro h
    rw [Over.OverMorphism.ext h] at e
    obtain ⟨m, n, e'⟩ := (C.lat _).1 ((C.u.ker _).1 (mul_eq_right.1 e.symm))
    exact ⟨m, n, mul_left_cancel₀ C.c_ne (congrFun e' i)⟩
  · rintro ⟨m, n, h⟩
    rw [(C.u.ker fun _ => C.c * (z - z')).2 ((C.lat _).2 ⟨m, n, by rw [h]⟩), _root_.one_mul] at e
    exact congrArg (·.left) e
end GlobalTheory.CompRat.Weber
