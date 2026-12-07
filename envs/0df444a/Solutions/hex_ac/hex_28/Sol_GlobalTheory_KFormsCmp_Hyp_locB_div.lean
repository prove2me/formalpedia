-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.locB_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:44.82349+00:00
-- url     : https://prove2.me/submissions/b72df748-a137-4524-a84d-68e0618d24b3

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
import Theorems.hex_11.hex_64.Thm_GlobalTheory_KFormsCmp_congSub_conj
import Theorems.hex_84.hex_70.Thm_GlobalTheory_KFormsCmp_Ext_mul
import Theorems.hex_7a.hex_13.Thm_GlobalTheory_KFormsCmp_Ext_inv
import Theorems.hex_af.hex_2f.Thm_GlobalTheory_KFormsCmp_locB_top
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_KFormsCmp_locB_some
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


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
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
variable {T}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) {i : ℕ} {b : Option (T.L.β i)} (hb : b = none → i = D.R.m) {P : T.SB}
    {κ κ' : T.AutX i} (h : ∃ v, LocB T i b P κ v) (h' : ∃ v, LocB T i b P κ' v) : ∃ v, LocB T i b P (κ⁻¹ * κ') v := by
  cases b with
  | some al =>
    rw [locB_some] at h h' ⊢
    exact mul_mem (inv_mem h) h'
  | none =>
    obtain rfl := hb rfl
    obtain ⟨v, h⟩ := h
    obtain ⟨v', h'⟩ := h'
    obtain ⟨j, hj, jx, k, hk, he, rfl, -⟩ := (locB_top T P κ v).1 h
    obtain ⟨j', hj', jx', k', hk', he', rfl, -⟩ := (locB_top T P κ' v').1 h'
    have hJ : (j⁻¹ * j')⁻¹ ∈ T.Jtop P := inv_mem (mul_mem (inv_mem hj) hj')
    have hE := (he.inv.mul he').inv
    refine ⟨_, (locB_top T P _ _).2 ⟨j⁻¹ * j', mul_mem (inv_mem hj) hj', jx⁻¹ * jx',
      (jx⁻¹ * jx')⁻¹ * k⁻¹ * ((jx⁻¹ * jx')⁻¹)⁻¹ * k', mul_mem (congSub_conj (H.stab hJ hE) (inv_mem hk)) hk',
      he.inv.mul he', by group, rfl⟩⟩
end Hyp
end GlobalTheory.KFormsCmp
