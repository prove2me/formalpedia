-- Prove2me | solution 1 for Formalism.MainNotions.Pk.admissible_top_line_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:58.408044+00:00
-- url     : https://prove2.me/submissions/6d9b173f-7a3a-4203-9866-0b3c83c2b497

import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Theorems.hex_70.hex_13.Thm_Formalism_MainNotions_Pk_dlSizeF
import Theorems.hex_cc.hex_30.Thm_Formalism_MainNotions_Pk_level_prime_items_large_scale
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_Pk_admissible_sum_over_primes
import Theorems.hex_80.hex_a2.Thm_Formalism_MainNotions_DIV_Proofs_excSplit_large
import Theorems.hex_6d.hex_04.Thm_Formalism_MainNotions_J_family_bad_choice_bound
import Theorems.hex_0e.hex_e6.Thm_Formalism_MainNotions_J_family_dyadic_order_consequences
import Theorems.hex_12.hex_d4.Thm_Formalism_MainNotions_J_family_four_choice_conditions
import Theorems.hex_b5.hex_4f.Thm_Formalism_MainNotions_J_family_good_twists_condition
import Theorems.hex_d4.hex_ad.Thm_Formalism_MainNotions_J_family_levelPrime_summary_closed
import Theorems.hex_3d.hex_03.Thm_Formalism_MainNotions_J_family_logDerivative_regulator_bound
import Theorems.hex_80.hex_68.Thm_Formalism_MainNotions_J_family_mean_shares_windows
import Theorems.hex_4c.hex_3e.Thm_Formalism_MainNotions_J_family_rank_count_bound
import Theorems.hex_9b.hex_43.Thm_Formalism_MainNotions_J_family_scale_epsilon_condition
import Theorems.hex_fb.hex_9b.Thm_Formalism_MainNotions_J_family_served_orbit_counts_agree
import Theorems.hex_30.hex_0e.Thm_Formalism_MainNotions_J_family_served_orbits_band
import Theorems.hex_4e.hex_de.Thm_Formalism_MainNotions_J_family_served_prime_lattices
import Theorems.hex_00.hex_17.Thm_Formalism_MainNotions_J_family_sizes_depths_thresholds
import Theorems.hex_e6.hex_72.Thm_Formalism_MainNotions_J_full_rank_family_of_eventually_nuFull
import Theorems.hex_fd.hex_65.Thm_Formalism_MainNotions_J_lemma_on_tops_holds
import Theorems.hex_8b.hex_b4.Thm_Formalism_MainNotions_J_orbits_and_orders_hold
import Theorems.hex_3a.hex_ab.Thm_Formalism_MainNotions_J_slopes_family_of_column_values
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_flipTwoThree_two_le_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution {C3 crystallineComparison C0 CH : ℝ} (E : ExtC Fm C3 crystallineComparison) (B : BrC Fm) (hCh : ChosenE Fm C0 CH) (hT : TuSize Fm)
    (hTw : TwGood Fm) : LocalQuadraticParts.AdmCF Fm := by
  have hDl := dlSizeF Fm
  obtain ⟨Cb, x25, h25⟩ := B.br25
  obtain ⟨x10, h10⟩ := level_prime_items_large_scale Fm hT hDl E.gl10
  obtain ⟨C₅, h59⟩ := UnusedSlot33.field_lemmas_except_seven
  obtain ⟨xD, hD⟩ := hDl
  refine ⟨J.full_rank_family_of_eventually_nuFull Fm E.nuFull, J.family_served_prime_lattices Fm E.linkG, admissible_sum_over_primes Fm E.linkG,
    J.family_served_orbits_band Fm E.localLemmaThreeThreeTwo E.g32, J.family_scale_epsilon_condition Fm E.n33,
    J.family_logDerivative_regulator_bound Fm ⟨xD, fun x hx i => ⟨hD x hx i, by linarith [flipTwoThree.two_le_rdE (Fm.D x i).host]⟩⟩,
    J.slopes_family_of_column_values Fm hT ⟨xD, hD⟩ E.gl23.1 E.gl23.2 B.colVal,
    J.family_rank_count_bound Fm Cb (fun x hx i => (E.gl24.1 x hx i).2.2.2.2.2.2.2.1) E.gl24.2
      ⟨max x25 (Fm.x1 + 1), fun x hx i => ?_⟩,
    J.family_levelPrime_summary_closed Fm crystallineComparison hT ⟨xD, hD⟩ ⟨x10, fun x hx i => ⟨fun u => (h10 x hx i u).1,
      fun u => (h10 x hx i u).2.1⟩⟩,
    J.family_sizes_depths_thresholds Fm E.gTauSz E.gTa (DIV.Proofs.excSplit_large Fm), J.family_good_twists_condition Fm hTw, J.family_mean_shares_windows Fm E.g69, J.family_served_orbit_counts_agree Fm, J.orbits_and_orders_hold,
    J.family_dyadic_order_consequences Fm 100 (fun x i => (h59 (Fm.D x i) (Fm.L x i).sc).2.2.2.1), J.lemma_on_tops_holds,
    J.family_four_choice_conditions Fm C0 CH hCh, J.family_bad_choice_bound Fm C0 CH hCh⟩
  have e5 : Fm.x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  obtain ⟨a, b⟩ := h25 x (le_trans (le_max_left _ _) hx) i
  exact ⟨(Fm.sizes x e5 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, a, b⟩
end Formalism.MainNotions.Pk
