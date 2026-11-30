-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:18.308798+00:00
-- url     : https://prove2.me/submissions/608635e7-f484-403b-b7eb-4ff9519a5444

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_8c.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_X_pow_d0cfac707d49
import Theorems.hex_c2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_prod_X_pow_b266fba11456
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_81.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_eval_eq_zero_of_mem_mcPts_db46e4f02c8a
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) {p : ℕ} (hp : p ∈ D.S) {w : (Σ k, ι k) → ℂ}
    (hw : w ∈ mcPts (mCoordIdeal D.y)) {dG dH : K → ℕ} {G H : MRing ι} (hG : IsMultiHomog G dG)
    (hH : IsMultiHomog H dH) (hdeg : (fun k => (dG k : ℤ) - dH k) = D.vdeg p)
    (hrel : aeval D.y G * aeval D.y (D.vden p) = aeval D.y (D.vnum p) * aeval D.y H)
    (hHw : eval w (map (Int.castRingHom ℂ) H) ≠ 0) :
    D.vertFactor p w = ‖eval w (map (Int.castRingHom ℂ) G) / eval w (map (Int.castRingHom ℂ) H)‖ := by
  classical
  have hc : ∃ c : (k : K) → ι k, ∀ k, w ⟨k, c k⟩ ≠ 0 :=
    ⟨fun k => (hw.1 k).choose, fun k => (hw.1 k).choose_spec⟩
  rw [ComponentData.vertFactor, dif_pos hc]
  have hwc : ∀ k, w ⟨k, hc.choose k⟩ ≠ 0 := hc.choose_spec
  generalize hc.choose = c at hwc ⊢
  set b := D.vdeg p with hbdef
  obtain ⟨bf, bg, hf, hg, -⟩ := (D.vertical p hp).degrees
  set Mn : MRing ι := ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (-b k).toNat with hMn
  set Mp : MRing ι := ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (b k).toNat with hMp
  have hyc : ∀ k, D.y ⟨k, c k⟩ ≠ 0 := by
    intro k h
    apply hwc k
    have hX := isMultiHomog_X_pow (ι := ι) ⟨k, c k⟩ 1
    rw [pow_one] at hX
    have := eval_eq_zero_of_mem_mcPts hw (mem_mCoordIdeal_of_aeval_eq_zero D.y hX (by simpa using h))
    simpa using this
  have hHy : aeval D.y H ≠ 0 := fun h =>
    hHw (eval_eq_zero_of_mem_mcPts hw (mem_mCoordIdeal_of_aeval_eq_zero D.y hH h))
  have hgy : aeval D.y (D.vden p) ≠ 0 := fun h =>
    (D.vertical p hp).den_not_mem (mem_mCoordIdeal_of_aeval_eq_zero D.y hg h)
  have hGy : aeval D.y G = aeval D.y (D.vnum p) * aeval D.y H / aeval D.y (D.vden p) := by
    rw [eq_div_iff hgy, hrel]
  have hmono : aeval D.y Mn = chartMono D.y c (-b) * aeval D.y Mp := by
    simp only [hMn, hMp, chartMono, map_prod, map_pow, aeval_X, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, Pi.neg_apply, ← zpow_add₀ (hyc k)]
    congr 1
    omega
  have hZ : eval w (map (Int.castRingHom ℂ) Mn) * zMono w c b = eval w (map (Int.castRingHom ℂ) Mp) := by
    simp only [hMn, hMp, zMono, map_prod, map_pow, map_X, eval_X, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hwc k)]
    congr 1
    omega
  have hMpw : eval w (map (Int.castRingHom ℂ) Mp) ≠ 0 := by
    simp only [hMp, map_prod, map_pow, map_X, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hwc k)
  have hval : IsValueAt D.y (aeval D.y (D.vnum p) / aeval D.y (D.vden p) * chartMono D.y c (-b)) w
      (eval w (map (Int.castRingHom ℂ) (G * Mn)) / eval w (map (Int.castRingHom ℂ) (H * Mp))) := by
    refine ⟨dG + fun k => (-b k).toNat, G * Mn, H * Mp, isMultiHomog_mul hG (isMultiHomog_prod_X_pow c _),
      ?_, ?_, ?_, ?_, rfl⟩
    · have h := isMultiHomog_mul hH (isMultiHomog_prod_X_pow c fun k => (b k).toNat)
      convert h using 1
      funext k
      have := congrFun hdeg k
      simp only [Pi.add_apply] at this ⊢
      omega
    · rw [map_mul]
      refine mul_ne_zero hHy ?_
      simp only [hMp, map_prod, map_pow, aeval_X]
      exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hyc k)
    · rw [map_mul, map_mul, hmono, hGy]
      ring
    · rw [map_mul, map_mul]
      exact mul_ne_zero hHw hMpw
  rw [valAt_eq hw hval, ← norm_mul]
  congr 1
  rw [map_mul, map_mul, map_mul, map_mul, div_mul_eq_mul_div, mul_assoc, hZ, mul_div_mul_right _ _ hMpw]
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
