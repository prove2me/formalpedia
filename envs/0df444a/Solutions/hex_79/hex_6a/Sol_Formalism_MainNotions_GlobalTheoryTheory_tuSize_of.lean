-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.tuSize_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:56.568138+00:00
-- url     : https://prove2.me/submissions/b4c53109-4195-4753-bde7-f85fa7b762ce

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3a.hex_12.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_logXu
import Theorems.hex_f8.hex_5d.Thm_Formalism_MainNotions_GlobalTheoryTheory_logGam_le
import Theorems.hex_87.hex_e7.Thm_Formalism_MainNotions_GlobalTheoryTheory_m_large
import Theorems.hex_51.hex_b4.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuGe_of
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9e.hex_df.Thm_Formalism_MainNotions_StandardLattice_factDstar_fam
import Theorems.hex_83.hex_5b.Thm_Formalism_MainNotions_StandardLattice_factDuStar_fam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 C x0 : ℝ)
    (h : ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, StandardLattice.Conclusion5₂ (Fm.D x i) (Fm.L x i).sc C0 C)
    (hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ), StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w)
    (hC : C ≤ Fm.CTu) : TuSize Fm := by
  obtain ⟨x1', hB⟩ := hB
  obtain ⟨x2, hm⟩ := m_large Fm ((4 * max C 0 + 4) / 31)
  refine ⟨max (max x0 x1') (max x2 (Fm.x1 + 1)), fun x hx i => ?_⟩
  have hxa : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x1' ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨Δ, w, hDB⟩ := hB x hxb hxd i
  obtain ⟨-, h5c, -⟩ := h x hxa hxd i
  have hL1 : 1 ≤ (Fm.L x i).sc.L :=
    Real.one_le_rpow (Fm.L x i).sc.one_lt_alt.le (Fm.L x i).sc.eps_pos.le
  have hm0 : 0 ≤ ((Fm.D x i).R.m : ℝ) := Nat.cast_nonneg _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hmm := hm x hxc hxd i
  rw [div_le_iff₀ (by norm_num)] at hmm
  have hΓ := fun u => logGam_le Fm x hxd i u
  refine ⟨tuGe_of _ _ C0 C Δ w h5c hDB (StandardLattice.factDuStar_fam Fm x hxd i) (StandardLattice.factDstar_fam Fm x hxd i) hΓ ?_,
    fun u => ?_⟩
  · have h1 : max C 0 * ((Fm.L x i).sc.L + 1) ≤ max C 0 * (2 * (Fm.L x i).sc.L) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    nlinarith
  · have hXpos : 0 < ((Fm.D x i).mem u).A.Xu :=
      Real.rpow_pos_of_pos (div_pos ((Fm.D x i).mem u).A.Dstar_pos
        (by exact_mod_cast ((Fm.D x i).mem u).A.duStar_pos)) _
    have hexp : Real.exp (StandardLattice.logXuD (Fm.D x i) u) = ((Fm.D x i).mem u).A.Xu := by
      rw [← jnt_logXu _ (StandardLattice.factDuStar_fam Fm x hxd i) (StandardLattice.factDstar_fam Fm x hxd i) u,
        Real.exp_log hXpos]
    have hTs : ((Fm.D x i).mem u).A.Tstar = ((Fm.D x i).mem u).A.Xu *
        ((Fm.D x i).mem u).A.GamP ^ (-(2 : ℝ) / (((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.k)) := rfl
    obtain ⟨hw1, hw2⟩ := (Fm.D x i).T_win u
    obtain ⟨-, hup, -⟩ := h5c Δ w hDB ((Fm.D x i).mem u).A.GamP ((Fm.D x i).mem u).A.one_lt_gammaP.le u
      (by rw [hexp]; exact hw1)
      (by rw [hexp]; calc _ ≤ _ := hw2
            _ = _ := by rw [hTs]; ring)
    have hmL : 0 ≤ ((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L := by positivity
    calc _ ≤ C * (Fm.D x i).R.m * (Fm.L x i).sc.L := hup
      _ = C * (((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L) := by ring
      _ ≤ Fm.CTu * (((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L) := mul_le_mul_of_nonneg_right hC hmL
      _ = Fm.CTu * (Fm.D x i).R.m * (Fm.L x i).sc.L := by ring
end Formalism.MainNotions.GlobalTheoryTheory
