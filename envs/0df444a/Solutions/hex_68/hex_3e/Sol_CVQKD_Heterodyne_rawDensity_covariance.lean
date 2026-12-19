-- Prove2me | solution 1 for CVQKD.Heterodyne.rawDensity_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:10.753312+00:00
-- url     : https://prove2.me/submissions/9433babf-356d-4269-8aa9-6537e8dc4894

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_d5.hex_7e.Thm_CVQKD_Heterodyne_eveBra_record_covariance

noncomputable section

/-! The literal ordinary heterodyne output density, retaining the entire Eve
Hilbert space and both honest continuous records. Acceptance is subnormalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 800000

theorem solution (n : ℕ) (U : ModeUnitary n)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (sandwichMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) z =
      rawDensity n ρ ((recordAction n U).symm z) := by
  have hb := eveBra_record_covariance (E := E) n U
    ((recordAction n U).symm z).1 ((recordAction n U).symm z).2
  have hz : (outcomeAction n U ((recordAction n U).symm z).1,
      outcomeAction n U ((recordAction n U).symm z).2) = z :=
    (recordAction n U).apply_symm_apply z
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  dsimp only at hx hy
  rw [hx, hy] at hb
  simp only [rawDensity, sandwichMap_comp, hb]
