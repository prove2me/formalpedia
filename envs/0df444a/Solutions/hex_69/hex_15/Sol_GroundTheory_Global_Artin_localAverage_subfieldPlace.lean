-- Prove2me | solution 1 for GroundTheory.Global.Artin.localAverage_subfieldPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:21.852462+00:00
-- url     : https://prove2.me/submissions/7461ddb9-21cc-4928-9ca2-38abe6f92530

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Theorems.hex_50.hex_35.Thm_GroundTheory_Global_Artin_cosetAverage_pow_eq_cosetAvg
import Theorems.hex_6b.hex_67.Thm_GroundTheory_Global_Artin_cosetAverage_map_mulEquiv
import Theorems.hex_57.hex_f4.Thm_GroundTheory_Global_Artin_fixedFieldFun_conj
import Theorems.hex_dc.hex_7f.Thm_GroundTheory_Global_Artin_inertia_fixedField_smul_eq
import Theorems.hex_13.hex_29.Thm_GroundTheory_Global_Artin_isArithFrobAt_fixedFieldMulEquiv_iff
import Theorems.hex_c5.hex_80.Thm_GroundTheory_Global_localAverage_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
namespace GroundTheory.Global.Artin
theorem _root_.solution {f : H → ℂ} (hf : IsClassFun f) (w : HeightOneSpectrum (𝓞 L))
    (x : Gal(L/K)) (φx : H) (hφx : IsArithFrobAt (𝓞 (fixedField H)) φx (x • w.asIdeal))
    [Fintype ((MulAut.conj x • w.asIdeal.inertia Gal(L/K) : Subgroup Gal(L/K)).subgroupOf H)]
    (k : ℕ) :
    localAverage L (subfieldPlace H w x) (fixedFieldFun H f) k =
      cosetAvg ((MulAut.conj x • w.asIdeal.inertia Gal(L/K) : Subgroup Gal(L/K)).subgroupOf H)
        φx f k := by
  have : (x • w).asIdeal.LiesOver (subfieldPlace H w x).asIdeal := liesOver_subfieldPlace H w x
  rw [localAverage_eq (subfieldPlace H w x) (fixedFieldFun H f) (fixedFieldFun_conj H hf) (x • w)
    (φ := fixedFieldMulEquiv H φx) ((isArithFrobAt_fixedFieldMulEquiv_iff H φx _).2 hφx) k,
    asIdeal_smul, inertia_fixedField_smul_eq, ← map_pow, fixedFieldFun,
    cosetAverage_map_mulEquiv, cosetAverage_pow_eq_cosetAvg]
end GroundTheory.Global.Artin
