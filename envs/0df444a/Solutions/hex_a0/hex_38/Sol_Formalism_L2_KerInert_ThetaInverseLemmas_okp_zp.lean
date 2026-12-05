-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.okp_zp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:38.180219+00:00
-- url     : https://prove2.me/submissions/5b743ff0-8feb-476b-ab74-a6c656de20d7

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_94.hex_ad.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_closed
import Theorems.hex_ba.hex_e9.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_intPair
import Theorems.hex_49.hex_cc.Thm_Formalism_MainNotions_Ext_CutA_zc_continuous
import Theorems.hex_41.hex_14.Thm_Formalism_MainNotions_Ext_CutA_zc_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
theorem solution (u : ℤ_[p]) : (zc u, zc u) ∈ OKp D lam := by
  have hf : Continuous (fun z : ℤ_[p] => (zc z, zc z)) := zc_continuous.prodMk zc_continuous
  have hu : u ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) := PadicInt.denseRange_intCast u
  have h := map_mem_closure hf hu (t := OKp D lam) (by
    rintro _ ⟨n, rfl⟩
    simpa [zc_int] using okp_intPair D lam n)
  rwa [(okp_closed D lam).closure_eq] at h
