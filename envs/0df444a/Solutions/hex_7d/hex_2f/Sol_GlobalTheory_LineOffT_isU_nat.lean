-- Prove2me | solution 1 for GlobalTheory.LineOffT.isU_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:51:37.582844+00:00
-- url     : https://prove2.me/submissions/ec71bd79-894f-4ee9-9374-e905e61f05ac

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedP
import Definitions.hex_5a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacedBesselPairLattice
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAMulMemIntAt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLocalComponentData
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_c0.Thm_GlobalTheory_FinPl_UnitAt_incA_mul_mem_intAt
import Theorems.hex_70.hex_3e.Thm_GlobalTheory_GoodPos_IsU_of_pres
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
open Matrix GlobalTheory.GoodPos
open GlobalTheory GlobalTheory.LineOffT
variable {D : D7}
namespace GlobalTheory.LineOffT
theorem _root_.solution {x : GlobalTheory.FinPl.Pl D} {N : ℕ} (hN : (N : 𝓞 D.host.F) ∉ x.asIdeal) : IsU x (incA D (N : D.host.E)) := by
  have h0 : (N : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 fun h => hN (by rw [h, Nat.cast_zero]; exact zero_mem _)
  refine IsU.of_pres (inU _ h0).mul_inv ?_ ?_
  · refine UnitAt.incA_mul_mem_intAt (N := 1)
      (by rw [Int.cast_one]; exact (Ideal.ne_top_iff_one _).1 x.isPrime.ne_top) ?_
    rw [one_smul]
    exact isIntegral_natCast _
  · refine UnitAt.incA_mul_mem_intAt (c := (N : D.host.E)⁻¹) (N := (N : ℤ)) (by rwa [Int.cast_natCast]) ?_
    rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ h0]
    exact isIntegral_one
end GlobalTheory.LineOffT
