-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FibGr.off_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:01.468377+00:00
-- url     : https://prove2.me/submissions/484f828a-9de7-4755-bb2d-63c0acc6c235

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Theorems.hex_34.hex_2d.Thm_CrystallineSemistableComparison_RL_gr
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_CompanionTheory_GrForm_a_eq
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_GrForm_form_eq
import Theorems.hex_fe.hex_3e.Thm_GlobalTheory_CompanionTheory_GrForm_form_sub_mem
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_72.hex_7f.Thm_GlobalTheory_CompanionTheory_GrForm_rep_neg
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_GrForm_sum_wz_sub
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.GrForm (wz wz_mem rep_add rep_neg sum_wz_sub rep_congr a_eq form_eq form_sub_mem)
open GlobalTheory.CompanionTheory.GrCech (mulMor mulT_congr mulMor_add mulMor_mul mulMor_smul res_res pull_mk)
variable {b : Base} {L : b.Fun} {Y : Scheme.{0}} {qY : Y ⟶ Spec (CommRingCat.of b.R)} (𝔭 : Pts L qY)
namespace GlobalTheory.CompanionTheory.FibGr
theorem _root_.solution (hLoc : KH.LocGr) {Q : ObjectProperty (Thick L)} {d : ℕ} (E : Frame (sP Q) d) (σ : ∀ T, E.D ⟶ T)
    (hGr : E.GrConst (sFil Q)) (hbot : (sFil Q 1).S E.D = ⊥) (Qp : Poly (sP Q)) (r j : ℕ)
    (hC : ∀ r' : ℤ, r' ≤ (r : ℤ) + 1 → Qp.Crit (sFil Q) r') (hj : j ≠ r) : Subsingleton (HU (GF L r) Q j) := by
  have hF : IsFil (sP Q) (sFil Q) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil Q
  obtain ⟨h1, hL⟩ := hLoc Qp hF E σ hGr (r : ℤ) hC j
  rcases lt_or_gt_of_ne hj with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, r = j + (q + 1) := ⟨r - j - 1, by omega⟩
    obtain ⟨h2, -⟩ := hL (q + 1) (by push_cast; ring)
    refine ⟨fun a c => ?_⟩
    have z : ∀ c : CH.H (gr (sFil Q) (((j + (q + 1) : ℕ) : ℤ))) j, c = 0 := by
      intro c
      obtain ⟨x, hx, f, hf, rfl, hs⟩ := h2 c
      have hx0 : ∀ I, x I = 0 := fun I => by
        have h3 : (sFil Q ((q + 1 : ℕ) : ℤ)).S E.D ≤ (sFil Q 1).S E.D := hF.anti (by push_cast; omega) _
        exact Ideal.mem_bot.1 (hbot ▸ h3 (hx I))
      have f0 : f = 0 := funext fun s => Subtype.ext (by
        refine (hs s).trans ?_
        have e0 : ∀ I : Idx j d, E.form σ I.1 (x I) s = 0 := fun I => by
          rw [hx0 I]
          unfold Frame.form
          rw [map_zero, mul_zero]
        have e1 : (∑ I : Idx j d, E.form σ I.1 (x I) s) = 0 := Finset.sum_eq_zero fun I _ => e0 I
        exact (congrArg (Ideal.Quotient.mk _) e1).trans (map_zero _))
      subst f0
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)
    exact (z a).trans (z c).symm
  · exact h1 (by exact_mod_cast h)
end GlobalTheory.CompanionTheory.FibGr
