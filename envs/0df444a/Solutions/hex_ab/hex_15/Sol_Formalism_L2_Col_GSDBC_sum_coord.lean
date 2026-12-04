-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.sum_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:57.359159+00:00
-- url     : https://prove2.me/submissions/10642318-6380-4da5-b606-0ffc532a08d7

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] (ι : K →+* L)
open Formalism.L2.Col.GSDBC
variable {ι} {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
variable (F : CoefFrame ι)
namespace Formalism.L2.Col.GSDBC
theorem _root_.solution (x : S'.V) : ∑ k, F.e k • b.j (b.coord F k x) = x := by
  have h1 : ∀ k, b.j (b.coord F k x) = ∑ i, ι (F.c (b.bas.repr x i) k) • b.bas i := fun k => by
    rw [coord, b.j_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [b.bas_apply]
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [← b.bas.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_rhs => rw [F.spec (b.bas.repr x i)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end Formalism.L2.Col.GSDBC
