-- Prove2me | solution 1 for GlobalTheory.CycAwayReg.isDedekindDomain_cycAway_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:48:12.690343+00:00
-- url     : https://prove2.me/submissions/b3295e96-7cb3-4c15-8677-6837a081d1e5

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_99.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLocalizationOfLeClosure
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Theorems.hex_45.hex_d9.Thm_GlobalTheory_CycAwayReg_isDedekindDomain_closure
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.CycAwayReg
open NumberField
namespace GlobalTheory.CycAwayReg
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) : IsDedekindDomain (cycAway n) := by
  haveI : NeZero n := ⟨hn⟩
  let K := CyclotomicField n ℚ
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  have hz : IsPrimitiveRoot (φ (IsCyclotomicExtension.zeta n ℚ K)) n := hζ.map_of_injective φ.injective
  have he : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n hn
  obtain ⟨k, hk, hkc⟩ := hz.eq_pow_of_pow_eq_one he.pow_eq_one
  have hζk := hζ.pow_of_coprime k (hz.pow_iff_coprime (Nat.pos_of_ne_zero hn) k |>.1 (hkc ▸ he))
  have := isDedekindDomain_closure φ hζk
  rwa [map_pow, hkc] at this
end GlobalTheory.CycAwayReg
