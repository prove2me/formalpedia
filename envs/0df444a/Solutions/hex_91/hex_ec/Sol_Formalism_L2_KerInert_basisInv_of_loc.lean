-- Prove2me | solution 1 for Formalism.L2.KerInert.basisInv_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:57.341826+00:00
-- url     : https://prove2.me/submissions/e964a0f0-d7de-496f-bc3f-332a90db0a97

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_52.hex_7b.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_keyInt
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_range
import Theorems.hex_f1.hex_30.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauE_apply
import Theorems.hex_6e.hex_41.Thm_Formalism_L2_KerInert_basisInv_of_unitSubst
import Theorems.hex_38.hex_72.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp_eq_one
import Theorems.hex_78.hex_71.Thm_Formalism_MainNotions_Ext_CutA_okp_norm_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open ThetaInverseLemmas
theorem unitSubst_of_loc (hU : UnitSubstLoc) : UnitSubst := by
  intro D cc δ hcc hδ p _ hp5 hin lam C wq hC hW r A hAK hAp hAu
  have hp : p.Prime := Fact.out
  let M : Fin r → Fin r → ℂ_[p] × ℂ_[p] := fun i j =>
    (Formalism.MainNotions.GL3Theta.tauK D lam ⟨A i j, hAK i j⟩, Formalism.MainNotions.GL3Theta.tauKc D lam ⟨A i j, hAK i j⟩)
  have hM : ∀ i j, M i j ∈ Formalism.MainNotions.GL3Theta.OKp D lam := by
    intro i j
    obtain ⟨s, hs, c, hc⟩ := hAp i j
    have hs1 : ‖(s : ℂ_[p])‖ = 1 := by
      have hnd : ¬ (p : ℤ) ∣ (s : ℤ) := by
        intro h
        have h' : p ∣ s := by exact_mod_cast h
        exact (hp.coprime_iff_not_dvd.1 hs.symm) h'
      simpa using Formalism.MainNotions.Ext.CutA.norm_int_cp_eq_one (p := p) (s : ℤ) hnd
    have hc2 := Formalism.MainNotions.Ext.CutA.okp_norm_le D lam _ (okp_range D lam c)
    have h1 := congrArg (tauE D lam) hc
    have h2 := congrArg (fun x => tauE D lam (D.host.conj x)) hc
    simp only [map_mul, map_natCast] at h1 h2
    refine keyInt D lam _ ?_ ?_
    · show ‖lamC lam (D.host.φ₀ (A i j))‖ ≤ 1
      rw [← tauE_apply]
      have h3 : ‖(s : ℂ_[p]) * tauE D lam (A i j)‖ ≤ 1 := by
        rw [h1, tauE_apply]
        exact hc2.1
      rwa [norm_mul, hs1, one_mul] at h3
    · show ‖lamC lam (D.host.φ₀ (D.host.conj (A i j)))‖ ≤ 1
      rw [← tauE_apply]
      have h3 : ‖(s : ℂ_[p]) * tauE D lam (D.host.conj (A i j))‖ ≤ 1 := by
        rw [h2, tauE_apply]
        exact hc2.2
      rwa [norm_mul, hs1, one_mul] at h3
  have hE : ∀ j j', ∑ i, tauE D lam (A i j) * tauE D lam (D.host.conj (A i j')) = if j = j' then 1 else 0 := by
    intro j j'
    simp only [← map_mul, ← map_sum]
    rw [hAu j j']
    split_ifs <;> simp
  have hMu : ∀ j j', ∑ i, M i j * (M i j').swap = if j = j' then 1 else 0 := by
    intro j j'
    have e1 : (∑ i, M i j * (M i j').swap).1 = ∑ i, tauE D lam (A i j) * tauE D lam (D.host.conj (A i j')) := by
      simp only [M, Prod.fst_sum, Prod.fst_mul, Prod.fst_swap, tauE_apply]
      rfl
    have e2 : (∑ i, M i j * (M i j').swap).2 = ∑ i, tauE D lam (A i j') * tauE D lam (D.host.conj (A i j)) := by
      simp only [M, Prod.snd_sum, Prod.snd_mul, Prod.snd_swap, tauE_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine Prod.ext ?_ ?_
    · rw [e1, hE]
      by_cases h : j = j' <;> simp [h]
    · rw [e2, hE]
      by_cases h : j = j' <;> simp [h, eq_comm]
  obtain ⟨S, hS0, hSI, hSl, V, hV, hPV⟩ := hU D cc δ hcc hδ p hp5 hin lam C wq hC hW r M hM hMu
  exact ⟨S, hS0, hSI, fun i => hSl i, V, hV, hPV⟩
end Formalism.L2.KerInert
end
end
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
theorem solution (hU : UnitSubstLoc) : BasisInv := by
  exact basisInv_of_unitSubst (unitSubst_of_loc hU)
