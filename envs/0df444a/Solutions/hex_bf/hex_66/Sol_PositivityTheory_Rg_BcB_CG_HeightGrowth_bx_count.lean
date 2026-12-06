-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.bx_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:19.097006+00:00
-- url     : https://prove2.me/submissions/ecae1154-82fb-4f47-b387-1e371909d196

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_9d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_ncard_integers_le
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → (Bx E R).Finite ∧
    ((Bx E R).ncard : ℝ) ≤ C * Real.exp ((2 * Module.finrank ℚ E + 1) * R) := by
  classical
  obtain ⟨C₂, hC₂, hcount⟩ := GroundTheory.Automorphic.CuspidalSpectrum.exists_ncard_integers_le E
  set d := Module.finrank ℚ E
  refine ⟨C₂ * 2 ^ d, by positivity, fun R hR => ?_⟩
  have hT : 0 ≤ Real.exp (2 * R) := (Real.exp_pos _).le
  obtain ⟨hZf, hZc⟩ := hcount (Real.exp (2 * R)) hT
  set M := ⌊Real.exp R⌋₊
  set T : Finset E := ((Finset.Icc 1 M) ×ˢ hZf.toFinset).image fun p : ℕ × 𝓞 E => (p.2 : E) / p.1
  have hsub : Bx E R ⊆ (T : Set E) := by
    rintro α ⟨hv, m, hm, hmR, z, hz⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(m, z), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Set.Finite.mem_toFinset]
      refine ⟨⟨hm, Nat.le_floor hmR⟩, fun w => ?_⟩
      rw [hz, map_mul, InfinitePlace.map_natCast]
      have e : Real.exp (2 * R) = Real.exp R * Real.exp R := by rw [← Real.exp_add]; ring_nf
      rw [e]
      exact mul_le_mul hmR (hv w) (AbsoluteValue.nonneg _ _) (Real.exp_pos _).le
    · have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      show (z : E) / m = α
      rw [hz]; field_simp
  refine ⟨(Finset.finite_toSet T).subset hsub, ?_⟩
  have h1 : (Bx E R).ncard ≤ T.card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet T)
  have h2 : T.card ≤ M * hZf.toFinset.card := by
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  have h3 : (hZf.toFinset.card : ℝ) ≤ C₂ * (1 + Real.exp (2 * R)) ^ d := by
    rw [← Set.ncard_eq_toFinset_card _ hZf]; exact hZc
  have hM : (M : ℝ) ≤ Real.exp R := Nat.floor_le (Real.exp_pos _).le
  have h4 : (1 + Real.exp (2 * R)) ^ d ≤ 2 ^ d * Real.exp (d * (2 * R)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.one_le_exp (by linarith : (0:ℝ) ≤ 2 * R)]) _
  have e : Real.exp ((2 * d + 1) * R) = Real.exp R * Real.exp (d * (2 * R)) := by
    rw [← Real.exp_add]; ring_nf
  calc ((Bx E R).ncard : ℝ) ≤ (M : ℝ) * hZf.toFinset.card := by exact_mod_cast h1.trans h2
    _ ≤ Real.exp R * (C₂ * (2 ^ d * Real.exp (d * (2 * R)))) :=
        mul_le_mul hM (h3.trans (mul_le_mul_of_nonneg_left h4 hC₂)) (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = C₂ * 2 ^ d * Real.exp ((2 * d + 1) * R) := by rw [e]; ring
end PositivityTheory.Rg.BcB.CG.HeightGrowth
