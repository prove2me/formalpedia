-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.finOrdExists_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:31:06.118863+00:00
-- url     : https://prove2.me/submissions/7553373a-773c-4bec-8071-e3dec9999694

import Definitions.hex_9c.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowSt
import Definitions.hex_87.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowAlg
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9b.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_FinOrdExists
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Theorems.hex_3b.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_H1_phiPow_of_globalFns
import Theorems.hex_13.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_finOrdExists_of
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_50.hex_8f.Thm_GlobalTheory_ExpansionTotal_globalFns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem solution (hL : ReciprocityTheory.ChartRestriction.G.Out.Laws) : FinOrdExistsStatement := by
  first
  | exact (ReciprocityTheory.ChartRestriction.G.H1.finOrdExists_of (ReciprocityTheory.ChartRestriction.G.DVR.phiFun_of hL) (ReciprocityTheory.ChartRestriction.G.H1.phiPow_of_globalFns GlobalTheory.ExpansionTotal.globalFns))
  | (intros; exact (ReciprocityTheory.ChartRestriction.G.H1.finOrdExists_of (ReciprocityTheory.ChartRestriction.G.DVR.phiFun_of hL) (ReciprocityTheory.ChartRestriction.G.H1.phiPow_of_globalFns GlobalTheory.ExpansionTotal.globalFns)))
  | (apply GlobalTheory.ExpansionTotal.globalFns <;> first | assumption | infer_instance)
