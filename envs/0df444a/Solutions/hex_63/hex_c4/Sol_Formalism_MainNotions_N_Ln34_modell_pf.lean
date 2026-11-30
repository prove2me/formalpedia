-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.modell_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:25.468619+00:00
-- url     : https://prove2.me/submissions/c4844c09-f502-47e8-b096-617d0da2f856

import Definitions.hex_e5.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfL
import Definitions.hex_75.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfD
import Definitions.hex_08.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfK
import Definitions.hex_f9.hex_5e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPf
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_LiftingTheory_tr_pLL_ne
import Theorems.hex_45.hex_0e.Thm_Formalism_MainNotions_N_Ln34_MLD_model_lattice_filtration
import Theorems.hex_a5.hex_53.Thm_Formalism_MainNotions_N_Ln34_MLD_model_lattice_power
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_N_Ln34_MLF_nl_le
import Theorems.hex_c7.hex_6f.Thm_Formalism_MainNotions_N_Ln34_MLF_nl_sat
import Theorems.hex_89.hex_8e.Thm_Formalism_MainNotions_N_Ln34_MLF_nl_smulA
import Theorems.hex_7e.hex_25.Thm_Formalism_MainNotions_N_Ln34_MLJ_local_form
import Theorems.hex_64.hex_4a.Thm_Formalism_MainNotions_N_Ln34_MLK_lev_Eat_simple
import Theorems.hex_4a.hex_cb.Thm_Formalism_MainNotions_N_Ln34_MLL_exists_mul_gamma_Eat_pow_eq_Eat_pow
import Theorems.hex_52.hex_70.Thm_Formalism_MainNotions_N_Ln34_MLL_rec_WD
import Theorems.hex_c4.hex_d9.Thm_Formalism_MainNotions_N_Ln34_MLL_rec_lev
import Theorems.hex_68.hex_81.Thm_Formalism_MainNotions_N_Ln34_MLL_rec_u
import Theorems.hex_8f.hex_78.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__A_letE_d51e2b292398
import Theorems.hex_9d.hex_1b.Thm_P2M_Formalism_MainNotions_N_Ln34_MLH_nl___8f9a935921ad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : ModelLStep := by
  unfold ModelLStep modelLR recU
  intro D HW F Cm CA CB CK hA l _ hl K LL hG π' E hr h' hh' T hT hJ c
  obtain ⟨u₀, hu₀, hΛ⟩ := MLL.exists_mul_gamma_Eat_pow_eq_Eat_pow D HW F Cm CA CB CK hA l hl K LL hG π' E hr h'
  obtain ⟨hu, hu1⟩ := MLL.rec_u D HW l hl K LL hG
  have hwd := MLL.rec_WD D HW F Cm CA CB CK hA l hl K LL hG π' E hr T hT c
  have hlet := Formalism.MainNotions.ArcLiftingSetup.γA_letE ((HW l).W K 1 LL hG) ((HW l).W K 1 LL hG).gamK c
  have hlev := fun τ ζ (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ) a =>
    MLL.rec_lev D HW F Cm l hl K LL hG c τ ζ hpt a
  unfold ModelL
  refine ⟨MLF.nl_le _ _ _ _ _ _ _, fun x hx => MLH.nl_γ _ _ _ _ _ _ _ hu₀ hΛ hlet _ hlev hx,
    fun a ha x hx => MLF.nl_smulA _ _ _ _ _ _ _ ha hx,
    MLD.model_lattice_filtration D HW F Cm CA CB CK hA l hl K LL hG π' E hr h' hh' T hT hJ c,
    fun x hx k hk => MLF.nl_sat _ _ _ _ _ _ _ hwd ?_ hx k hk,
    MLD.model_lattice_power D HW F Cm CA CB CK hA l hl K LL hG π' E hr h' hh' T hT hJ c,
    fun x hx hγ => MLJ.local_form _ _ _ _ _ _ _ hwd hu₀ hΛ hlet _ hu hu1 hlev ?_ hx hγ⟩
  · rw [map_natCast]
    exact Formalism.MainNotions.LiftingTheory.tr_pLL_ne ((HW l).W K 1 LL hG)
  · intro τ ζ hpt
    obtain ⟨U, hU, hU0⟩ := MLK.lev_Eat_simple D HW l hl K LL hG π' E hr c ζ τ hpt
    refine ⟨U ^ h', ?_, ?_⟩
    · rw [map_pow, hU, mul_pow]
    · rw [map_pow]
      exact pow_ne_zero _ hU0
end Formalism.MainNotions.N.Ln34
