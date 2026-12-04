-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.famV_fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:17.298372+00:00
-- url     : https://prove2.me/submissions/a98995e2-b7f3-47fe-a8c1-25e7601b8f91

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_Ex_FamVal_pt_fst
import Theorems.hex_fc.hex_ce.Thm_GlobalTheory_Ex_FamVal_pt_tr
import Theorems.hex_d3.hex_3a.Thm_GlobalTheory_Ex_FamVal_indicatorIdempotent_eq_add_sum
import Theorems.hex_ed.hex_54.Thm_GlobalTheory_Ex_FamVal_uVal_eq
import Theorems.hex_14.hex_93.Thm_GlobalTheory_Ex_FamVal_famMult_eq
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_Ex_FamVal_famV_iff
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_13.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_pt_fst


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
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} {s : Fam D F k} {f : N.X → N.A → F} (h : ν.FamV s f) : N.FE k f := by
  intro mu α x
  let z : Sp F := IsLocalRing.closedPoint F
  have hJ := good ν z
  have H := (famV_iff ν z s f).1 h
  obtain ⟨⟨u, hu, hc⟩, hv⟩ := gen_fe (D := D) (F := F) hG k (ν.eX mu) (ν.eX α)
  have e := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).1 (s.fe _ _ u hu hc) _ (pt ν x).left z ν.J hJ
  rw [hv u hu hc _ (pt ν x) z ν.J hJ, trF_eq, ← Over.comp_left, indicatorIdempotent_eq_add_sum, pt_tr, uVal_eq, pt_fst, ← H] at e
  have e₁ := H (α + k • mu) x
  rw [map_add, map_nsmul, e] at e₁
  have e₂ := famMult_eq ν z k mu α
  refine (toStk z).injective ((Units.mul_left_inj (rgU ν z ^ k)).1 (e₁.trans ?_))
  erw [e₂]
  rw [← map_mul, ← _root_.mul_assoc, map_mul (toStk z)]
  change _ * _ * toStk z _ = _
  ring
end GlobalTheory.Ex.FamVal
