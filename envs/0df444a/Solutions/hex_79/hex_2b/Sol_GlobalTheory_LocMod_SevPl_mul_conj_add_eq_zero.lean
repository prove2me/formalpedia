-- Prove2me | solution 1 for GlobalTheory.LocMod.SevPl.mul_conj_add_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:35:14.358712+00:00
-- url     : https://prove2.me/submissions/f97ca3cc-e71d-465c-b3cb-028c0e0a7cfb

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_4c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlaces
import Theorems.hex_d8.hex_8d.Thm_GlobalTheory_LocMod_SevPl_ev_sum
import Theorems.hex_d3.hex_07.Thm_GlobalTheory_LocMod_SevPl_cP_cP
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_19.hex_9d.Thm_GlobalTheory_IdemSupport_delta_conj
import Theorems.hex_01.hex_96.Thm_GlobalTheory_IdemSupport_delta_of_isIdemAt
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_IdemSupport_ev_add
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_IdemSupport_ev_zero
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
import Theorems.hex_55.hex_f8.Thm_P2M_GlobalTheory_IdemSupport_Comp_ext__fca03773c563
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.SevPl
open GlobalTheory.IdemSupport
namespace GlobalTheory.LocMod.SevPl
theorem _root_.solution {D : D7} {Pg : Finset (HeightOneSpectrum (𝓞 D.host.E))} {E : Formalism.L2.Theta.AE D}
    (hE : IsIdemSum E Pg) {P P' : HeightOneSpectrum (𝓞 D.host.E)} (hP : P ∈ Pg) (hP' : P' ∈ Pg) (hne : P ≠ P')
    {e e' : Formalism.L2.Theta.AE D} (he : Formalism.L2.NTheta.IsIdemAt e P) (he' : Formalism.L2.NTheta.IsIdemAt e' P') :
    e * (e' + cA D e') = 0 := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  have hd := delta_of_isIdemAt hΦ he
  have hd' := delta_of_isIdemAt hΦ he'
  have hc' := delta_conj hΦ hd'
  have hne2 : P ≠ cP (D := D) P' := by
    intro hPc
    obtain ⟨⟨es, hes, rfl⟩, h0⟩ := hE
    have h1 : Φ (∑ Q ∈ Pg, es Q) P = 1 := by
      rw [ev_sum, Finset.sum_eq_single_of_mem P hP fun Q hQ hQP => ?_]
      · exact (delta_of_isIdemAt hΦ (hes P hP)).2.1
      · exact (delta_of_isIdemAt hΦ (hes Q hQ)).2.2 P (Ne.symm hQP)
    have h2 : Φ (cA D (∑ Q ∈ Pg, es Q)) P = 1 := by
      rw [map_sum, ev_sum, Finset.sum_eq_single_of_mem P' hP' fun Q hQ hQP => ?_]
      · rw [hPc]; exact (delta_conj hΦ (delta_of_isIdemAt hΦ (hes P' hP'))).2.1
      · refine (delta_conj hΦ (delta_of_isIdemAt hΦ (hes Q hQ))).2.2 P fun h => hQP ?_
        have h4 := congrArg (cP (D := D)) (h.symm.trans hPc)
        rwa [cP_cP, cP_cP] at h4
    have h3 := ev_mul (Φ := Φ) (∑ Q ∈ Pg, es Q) (cA D (∑ Q ∈ Pg, es Q)) P
    rw [h0, ev_zero, h1, h2, one_mul] at h3
    exact zero_ne_one h3
  refine hΦ.ext' (by rw [map_mul, hd.1, zero_mul, map_zero]) fun Q => ?_
  rw [ev_mul, ev_add, ev_zero]
  by_cases hQ : Q = P
  · subst hQ; rw [hd'.2.2 Q hne, hc'.2.2 Q hne2, add_zero, mul_zero]
  · rw [hd.2.2 Q hQ, zero_mul]
end GlobalTheory.LocMod.SevPl
