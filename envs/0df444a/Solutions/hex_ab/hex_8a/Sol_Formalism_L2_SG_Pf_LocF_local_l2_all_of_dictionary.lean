-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.local_l2_all_of_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:44.93779+00:00
-- url     : https://prove2.me/submissions/96095b77-39fc-4040-bc87-953bb35ba590

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
import Theorems.hex_35.hex_fd.Thm_Formalism_L2_SG_Pf_LocF_exists_const_l2SG_transport_eq_mul_lintegral
import Theorems.hex_76.hex_05.Thm_Formalism_L2_SG_Pf_LocF_sset_sub_UH
import Theorems.hex_54.hex_78.Thm_Formalism_L2_SG_Pf_LocF_bruhat_loc
import Theorems.hex_f8.hex_29.Thm_Formalism_L2_SG_Closed_NUnimodLoc_holds
import Theorems.hex_03.hex_92.Thm_Formalism_L2_SG_Closed_QuotProdK_holds
import Theorems.hex_01.hex_52.Thm_Formalism_L2_SG_Pf_LocF_muS_haar
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_SG_Pf_WFL_locHNProps_holds
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_4a.hex_38.Thm_Formalism_L2_SG_Pf_WuDec_NHloc_eq
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_a0.hex_f8.Thm_Formalism_L2_SG_Pf_WuDec_localRepresentationL2
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_1f.hex_6f.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wloc_inv
import Theorems.hex_96.hex_80.Thm_Formalism_L2_SG_Pf_WuDec_place_facts
import Theorems.hex_c6.hex_b6.Thm_Formalism_L2_SG_Pf_WuDec_quotAll_of
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_bf.hex_6e.Thm_QPK_prodSet_isClosed
import Theorems.hex_bc.hex_a4.Thm_QPK_prodSet_isGrp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
open Classical Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WuDec
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (hD : SDictAll) : L2ConditionAllChoices := by
  intro D hG X θ C u τ
  obtain ⟨μS, νl, Cc, hQ⟩ := quotAll_of Formalism.L2.SG.Closed.QuotProdK_holds Formalism.L2.SG.Pf.WFL.locHNProps_holds
    Formalism.L2.SG.Closed.NUnimodLoc_holds D X u
  obtain ⟨hL0, hLt⟩ := localRepresentationL2 X u hQ (vOf X τ)
  obtain ⟨β, hβm, hβ1⟩ := bruhat_loc X u hQ (vOf X τ)
  obtain ⟨hNc, hHc, hNg, hHg, hnorm, -⟩ := place_facts X u (vOf X τ)
  have hKc : IsClosed (NHloc X u (vOf X τ)) := by rw [NHloc_eq]; exact QPK.prodSet_isClosed hNc hHc
  have hKg : QPK.IsGrp (NHloc X u (vOf X τ)) := by rw [NHloc_eq]; exact QPK.prodSet_isGrp hNg hHg hnorm
  have hQ' := hQ
  obtain ⟨-, -, hloc, -⟩ := hQ'
  obtain ⟨hSv, hWv⟩ := hloc (vOf X τ)
  have hfK : ∀ s ∈ NHloc X u (vOf X τ), ∀ x, ‖X.Wloc u (vOf X τ) (s * x)‖ = ‖X.Wloc u (vOf X τ) x‖ := by
    rintro s ⟨m, hm, h, hh, rfl⟩ x
    exact norm_Wloc_inv X u (vOf X τ) (mul_mem_Sloc X u _ (Nloc_sub X u _ hm) (Hloc_sub X u _ hh)) x
  obtain ⟨c, hc0, hct, heq⟩ := exists_const_l2SG_transport_eq_mul_lintegral (n_eq' X) (X.B.I.ε (vOf X τ)) (C.isT τ).1 (C.isT τ).2.1 (C.isT τ).2.2.1
    (NHloc X u (vOf X τ)) hKc hKg (hD D X θ C u τ) (sset_sub_UH _) (muS_haar C u τ) (C.nuS_q u τ) hSv hWv hβm hβ1
    (X.Wloc u (vOf X τ)) (X.Wloc_cont u _) hfK
  have e : l2SG (C.nuS u τ) (wT C u τ) = c * ∫⁻ x, ‖X.Wloc u (vOf X τ) x‖ₑ ^ 2 ∂(νl (vOf X τ)) := heq
  rw [e]
  exact ⟨mul_ne_zero hc0 hL0, ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hct) (lt_top_iff_ne_top.2 hLt)⟩
end Formalism.L2.SG.Pf.LocF
