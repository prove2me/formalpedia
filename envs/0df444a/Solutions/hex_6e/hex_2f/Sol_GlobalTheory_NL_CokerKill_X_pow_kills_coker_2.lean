-- Prove2me | solution 2 for GlobalTheory.NL.CokerKill.X_pow_kills_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:40.545385+00:00
-- url     : https://prove2.me/submissions/ec044b13-3a32-4129-8dd2-03ec6b5420c2

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPow
import Theorems.hex_43.hex_91.Thm_GlobalTheory_NL_CokerKill_kills_of_cyclotomic
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_NL_CokerKill_exists_kernel_padic
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_Cyc_FontW_Cpl_equiv
import Theorems.hex_b9.hex_9b.Thm_GlobalTheory_Cyc_FontW_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_cd.hex_cf.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_main
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_NL_InvX_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_52.hex_70.Thm_GlobalTheory_NL_JumpsSES_jumps_ses_and_one
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_Per_CrysSubQuot_crys_sub_quot
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6e.hex_04.Thm_GlobalTheory_T_wachLattice_heights_from_hodgeJumps
import Theorems.hex_d4.hex_59.Thm_GlobalTheory_T_wachN_cokernel_killed_by_power
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory.NL.CokerKill
namespace GlobalTheory.NL.CokerKill
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), lem3 D HW F := by
  intro D HW F Cm l _ K s LL hG T₁ T₂ π M h c1 c2
  obtain ⟨_, hcomp, hu⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨χ, -, hφ, -, hX, hQ, -⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL hG
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := by
    haveI := K.2
    haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := Module.Finite.of_injective
      (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
    exact ⟨Module.finrank_pos.ne'⟩
  by_cases hπ : π.Onto
  swap
  · exact fun h => absurd h hπ
  obtain ⟨T₀, ι, hses⟩ := exists_kernel_padic K LL T₁ T₂ π hπ
  have c0 := (GlobalTheory.Per.CrysSubQuot.crys_sub_quot l _ _ (D.locT l) K LL _ T₀.ρ _ T₁.ρ ι.f ι.equiv).1
    hses.1 c1
  have hj := (GlobalTheory.NL.JumpsSES.jumps_ses_and_one D HW l K s LL hG T₀ T₁ T₂ ι π c1 hses).1
  exact kills_of_cyclotomic _ π (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) hu
    ((D.loc l).PD_p K) ((HW l).W_s K s LL hG) hφ hX hQ
    ((GlobalTheory.NL.IoXQ.main D HW F l K s LL hG).2.2.2.2.2.2 0).2
    (fun hl hs => Dvd.intro_left _ (GlobalTheory.TorsionCard.card_torsion_mul_finrank (D.loc l) K LL
      ((HW l).W K s LL hG) hl (hs ▸ hG.2.2.1)))
    c1 c2 (GlobalTheory.NL.N_basis D HW F l K s LL hG T₂ c2) M h
    (GlobalTheory.T.wachLattice_heights_from_hodgeJumps D HW F Cm l K s LL hG T₁ M h c1)
    (fun hJ => GlobalTheory.T.wachLattice_heights_from_hodgeJumps D HW F Cm l K s LL hG T₂ M h c2 fun τ i hτ a ha =>
      hJ τ i hτ a ((hj τ a).2 (Or.inr ha)))
    (GlobalTheory.T.wachN_cokernel_killed_by_power D HW F Cm l K s LL hG T₀ T₁ T₂ ι π c0 c1 c2 hses)
end GlobalTheory.NL.CokerKill
