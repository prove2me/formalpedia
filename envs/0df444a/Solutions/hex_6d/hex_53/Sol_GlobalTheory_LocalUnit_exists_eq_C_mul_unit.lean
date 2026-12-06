-- Prove2me | solution 1 for GlobalTheory.LocalUnit.exists_eq_C_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:59:49.273869+00:00
-- url     : https://prove2.me/submissions/0c5c8747-34e5-40f1-a18f-e401af06f558

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_44.hex_33.Thm_GlobalTheory_LocalUnit_exists_eq_C_mul
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_LocalUnit_constantCoeff_dvd
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {σ : Type} [Finite σ]
namespace GlobalTheory.LocalUnit
theorem _root_.solution [IsAlgClosed C] [IsLocalRing O] (hv : v.Integers O) {F G : MvPowerSeries σ O} {c : O}
    (hc : c ≠ 0) (h : F * G = MvPowerSeries.C c) :
    ∃ U : MvPowerSeries σ O, IsUnit U ∧ F = MvPowerSeries.C (constantCoeff F) * U := by
  haveI := hv.hom_inj.isDomain
  obtain ⟨U, hU⟩ := exists_eq_C_mul (constantCoeff_dvd hv hc h)
  refine ⟨U, ?_, hU⟩
  have ha : constantCoeff F ≠ 0 := fun h0 => hc (by
    rw [← constantCoeff_C (σ := σ) c, ← h, map_mul, h0, zero_mul])
  have h1 := congrArg constantCoeff hU
  rw [map_mul, constantCoeff_C] at h1
  rw [isUnit_iff_constantCoeff, mul_left_cancel₀ ha (h1.symm.trans (mul_one _).symm)]
  exact isUnit_one
end GlobalTheory.LocalUnit
