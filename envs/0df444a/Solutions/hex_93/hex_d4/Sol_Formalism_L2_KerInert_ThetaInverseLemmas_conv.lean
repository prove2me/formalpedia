-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.conv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:58.415666+00:00
-- url     : https://prove2.me/submissions/5a97bb1f-d0c9-429f-96b7-d22f91f33ad5

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_52.hex_7b.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_keyInt
import Theorems.hex_94.hex_ad.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_closed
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
theorem solution (σ : ℂ_[p] →+* ℂ_[p]) (hσ : IsConjP D lam σ) (x : ℂ_[p])
    (hx : x ∈ closure (Set.range fun k : D.host.K => lamC lam (D.host.φ₀ (k : D.host.E)))) (hx1 : ‖x‖ ≤ 1) :
    (x, σ x) ∈ OKp D lam := by
  have hσc : Continuous σ := by
    refine AddMonoidHomClass.continuous_of_bound σ 1 (fun y => ?_)
    rw [hσ.2 y, one_mul]
  have hU : IsOpen (Metric.closedBall (0 : ℂ_[p]) 1) := IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
  have hx' : x ∈ closure (Metric.closedBall (0 : ℂ_[p]) 1 ∩
      Set.range fun k : D.host.K => lamC lam (D.host.φ₀ (k : D.host.E))) :=
    hU.inter_closure ⟨by simpa using hx1, hx⟩
  have h := map_mem_closure (continuous_id.prodMk hσc) hx' (t := OKp D lam) (by
    rintro _ ⟨hy1, k, rfl⟩
    have hy1' : ‖tauK D lam k‖ ≤ 1 := by simpa [tauK] using hy1
    have hc : σ (tauK D lam k) = tauKc D lam k := hσ.1 k
    have hk := keyInt D lam k hy1' (by rw [← hc, hσ.2]; exact hy1')
    rw [← hc] at hk
    exact hk)
  rwa [(okp_closed D lam).closure_eq] at h
