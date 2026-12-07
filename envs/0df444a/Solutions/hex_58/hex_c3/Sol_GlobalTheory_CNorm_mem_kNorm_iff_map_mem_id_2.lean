-- Prove2me | solution 2 for GlobalTheory.CNorm.mem_kNorm_iff_map_mem_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:55:16.263638+00:00
-- url     : https://prove2.me/submissions/df806eef-8050-4ee2-9982-0e0ca482e0e1

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_a2.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCardLeIndexIInfOfPrimeStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowersStatement
import Definitions.hex_38.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitNotLocalKummerNormOfNotPowStatement
import Definitions.hex_b3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalPowersAtPlacesIndexLeStatement
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
theorem solution (p : ℕ) {F L : Type} [Field F] [Field L] (φ : F →+* L) (δ : F)
    (x : Fˣ) :
    x ∈ kNorm p φ δ ↔ Units.map (φ : F →* L) x ∈ kNorm p (RingHom.id L) (φ δ) := by 
  exact Iff.rfl
