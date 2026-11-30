-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.exists_exponent_e1_latticeInto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:47:18.868274+00:00
-- url     : https://prove2.me/submissions/6f6e915e-95a6-4f61-9e15-e9e002b1400f

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_1c.hex_59.Thm_Formalism_MainNotions_product_first_zeroth_parts_Ul_into
import Theorems.hex_09.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_T_into
import Theorems.hex_b9.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_exponent_e1_count_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (w : D.what₂.places.Pl) (i : ℕ)
    (h1 : (D.fm u).seenP w = false →
      Into D u w (fun φ => tpow D u (lossK D u C) • KT D u i φ) ((D.fm u).S i w) ((D.fm u).S (i + 1) w))
    (h2 : (D.fm u).seenP w = true → ∃ BV, IsBfam D u (i + 1) w BV ∧
      Into D u w (fun φ => tpow D u (lossK D u C) • KT D u i φ) ((D.fm u).S i w) (BV Finset.univ)) :
    ∃ e1 : ℕ, (e1 : ℝ) ≤ 4 * ∑ τ, (Wt D u τ : ℝ) + (C + 1) * D.R.f * D.R.N D.R.m ∧
      Into D u w (fun φ => tpow D u e1 • Uprod D u (i + 1) w (KT D u i φ)) ((D.fm u).S i w) ((D.fm u).S (i + 1) w) := by
  have hnn : ∀ τ : D.what₂.Tau, 0 ≤ 2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m := fun τ =>
    add_nonneg (by positivity) (mul_nonneg hC (Nat.cast_nonneg _))
  have hloss : (lossK D u C : ℝ) ≤ ∑ τ, (2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m) :=
    Nat.floor_le (Finset.sum_nonneg (fun τ _ => hnn τ))
  by_cases hs : (D.fm u).seenP w = true
  · obtain ⟨BV, hB, hK⟩ := h2 hs
    have hVV : VV D u w = Finset.univ.filter (fun v => (D.fm u).tauOf w v ∈ tops D) := by
      simp [LT.VVT, hs]
    set l' := (Finset.univ \ VV D u w).toList with hl'
    refine ⟨lossK D u C + (l'.map (fun v => 2 * Wt D u ((D.fm u).tauOf w v) + D.R.t)).sum, ?_, fun x hx => ?_⟩
    · refine le_trans ?_ (exponent_e1_count_bound C w)
      rw [hl', Finset.sum_map_toList,
        show (∑ τ, (2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m + if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0)) =
          ∑ τ, (2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m) +
            ∑ τ, (if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0) from Finset.sum_add_distrib]
      push_cast
      refine add_le_add hloss (le_of_eq ?_)
      rw [hVV, ← Finset.filter_not, Finset.sum_filter,
        ← Equiv.sum_comp ((D.fm u).tauOf w) (fun τ => if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0)]
    · obtain ⟨y1, hy1, e1⟩ := hK x hx
      obtain ⟨y2, hy2, e2⟩ := Ul_into hB (VV D u w).toList (Finset.nodup_toList _) Finset.univ
        (fun v _ => Finset.mem_univ v) y1 hy1
      rw [Finset.toList_toFinset] at hy2
      obtain ⟨y3, hy3, e3⟩ := T_into hB l' (Finset.nodup_toList _) (Finset.univ \ VV D u w) (fun v hv => by
        have hv' : v ∈ Finset.univ \ VV D u w := Finset.mem_toList.mp hv
        refine ⟨hv', fun ht => ?_⟩
        rw [hVV] at hv'
        exact (Finset.mem_sdiff.mp hv').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)) y2 hy2
      rw [hl', Finset.toList_toFinset, sdiff_self, Finset.bot_eq_empty] at hy3
      refine ⟨y3, by rw [← hB.1]; exact hy3, ?_⟩
      rw [e3, e2, e1]
      beta_reduce
      rw [map_smul, smul_smul]
      show _ = tpow D u _ • Ul D u (i + 1) (VV D u w).toList (KT D u i _)
      simp only [tpow, pow_add, mul_comm]
  · have hs' : (D.fm u).seenP w = false := by simpa using hs
    have hU : Uprod D u (i + 1) w = LinearMap.id := by
      simp [LT.Uprod, LT.VVT, hs']
    refine ⟨lossK D u C, ?_, ?_⟩
    · refine le_trans (le_trans hloss (Finset.sum_le_sum (fun τ _ => ?_))) (exponent_e1_count_bound C w)
      have : (0 : ℝ) ≤ if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0 := by
        split_ifs <;> positivity
      linarith
    · rw [hU]; exact h1 hs'
end Formalism.MainNotions.product_first_zeroth_parts
