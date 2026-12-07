-- Prove2me | solution 1 for P2M_GlobalTheory_KFormsCmp_ext_iff__55f3ca60da66
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:05.732645+00:00
-- url     : https://prove2.me/submissions/67d32adc-5716-49ab-a6a9-b8b80065d000

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_cb.hex_17.Thm_GlobalTheory_KFormsCmp_cpy_cpy
import Theorems.hex_34.hex_df.Thm_GlobalTheory_KFormsCmp_last_cpy
import Theorems.hex_ac.hex_6b.Thm_GlobalTheory_KFormsCmp_cpy_eN
import Theorems.hex_18.hex_f1.Thm_GlobalTheory_KFormsCmp_last_eN
import Theorems.hex_f1.hex_45.Thm_GlobalTheory_KFormsCmp_ext_top
import Theorems.hex_5d.hex_d2.Thm_GlobalTheory_KFormsCmp_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {E : Type} [Field E] {a n : ℕ}
namespace GlobalTheory.KFormsCmp
theorem _root_.solution (hn : n = a + 1) (jx : Sp E n ≃ₗ[E] Sp E n) (j : Sp E (a + 0) ≃ₗ[E] Sp E (a + 0)) :
    Ext a jx j ↔ (∀ y, jx (cpy E (a + 0) n y) = cpy E (a + 0) n (j y)) ∧ jx (Loc.eN E n a) = Loc.eN E n a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y => ext_top hn ?_ ?_, ext_top hn ?_ (h2 _)⟩
    · rw [h1, cpy_cpy hn, cpy_cpy hn]
    · rw [h2, last_cpy hn, last_cpy hn]
    · rw [h1, cpy_eN hn, map_zero]
  · rintro ⟨h1, h2⟩
    have e : ∀ x, jx x = cpy E (a + 0) n (j (cpy E n (a + 0) x)) + atNL E n a x • Loc.eN E n a := fun x => by
      conv_lhs => rw [decomp hn x]
      rw [map_add, map_smul, h1, h2]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [e, map_add, map_smul, cpy_cpy hn, cpy_eN hn, smul_zero]
      exact add_zero _
    · rw [e, map_add, map_smul, last_cpy hn, last_eN hn, zero_add, smul_eq_mul, mul_one]
end GlobalTheory.KFormsCmp
