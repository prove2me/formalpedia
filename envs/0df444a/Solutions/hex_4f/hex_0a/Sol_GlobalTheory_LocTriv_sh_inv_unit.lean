-- Prove2me | solution 1 for GlobalTheory.LocTriv.sh_inv_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:20:36.749155+00:00
-- url     : https://prove2.me/submissions/99163bb2-7eb3-4c33-a0f9-62d9a2744eab

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegral
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStarStatement
import Definitions.hex_d0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugatorsDifferByCentralizerStatement
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesTwistedUnitIntegral
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitEqNormAlmostAllPlacesStatement
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteBadPlacesPairs
import Theorems.hex_63.hex_6c.Thm_P2M_GlobalTheory_LocTriv_sh_mul__25cd59a17b60

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocTriv
namespace GlobalTheory.LocTriv
theorem _root_.solution {p : ℕ} [Fact p.Prime] (G : HTGroup p) (β : G.Cˣ) (hβ : sh G β = β) :
    sh G ((β⁻¹ : G.Cˣ) : G.C) = ((β⁻¹ : G.Cˣ) : G.C) := by
  have h : sh G β * sh G ((β⁻¹ : G.Cˣ) : G.C) = 1 := by
    rw [← sh_mul', Units.inv_mul, sh_one_eq]
  rw [hβ] at h
  calc sh G ((β⁻¹ : G.Cˣ) : G.C) = ((β⁻¹ : G.Cˣ) : G.C) * ((β : G.C) * sh G ((β⁻¹ : G.Cˣ) : G.C)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_one]
end GlobalTheory.LocTriv
