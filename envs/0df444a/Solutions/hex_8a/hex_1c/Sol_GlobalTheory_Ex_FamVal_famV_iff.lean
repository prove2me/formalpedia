-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.famV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:20.862834+00:00
-- url     : https://prove2.me/submissions/72b6cf1a-fbc3-4d00-94cf-8af3f5765ece

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_67.hex_76.Thm_GlobalTheory_Ex_FamVal_toStk_sF
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_Ex_FamVal_rg_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution {k : ℕ} (s : Fam D F k) (f : N.X → N.A → F) : ν.FamV s f ↔
    ∀ α x, toStk z (f α x) * (rgU ν z ^ k).val = sval (s.s (ν.eX α)) (pt ν x).left z ν.J := by
  refine forall₂_congr fun α x => ?_
  rw [← toStk_sF (good ν z), Units.val_pow_eq_pow_val, ← rg_eq, ← map_pow, ← map_mul]
  exact (toStk z).injective.eq_iff.symm
end GlobalTheory.Ex.FamVal
