-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_sup_real_fbab1ce3d537
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:16.821664+00:00
-- url     : https://prove2.me/submissions/fbca0444-85d1-4241-afc2-945d07021b9c

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Theorems.hex_2f.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_smul_31107621abc2
import Theorems.hex_fc.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_smul_c4c9a71ee6d9
import Theorems.hex_81.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_comb_68a4225f9a25
import Theorems.hex_0e.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_quad_f04d70732f1f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f7.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_sum_eq_sqrt_gram_970af5b32d23
import Theorems.hex_57.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_int_d3c65d448462
import Theorems.hex_ed.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_zsum_7b336dee99fa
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) {c : ℝ} (hc : 0 < c)
    (hsup : ∀ F : MRing ι, IsMultiHomog F (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n F)
    (a : Fin r → ℝ) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal d.y)) :
    ‖comb f a z‖ / d.A.h z ^ n ≤
      c * Real.sqrt (a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a)) := by
  have hint : ∀ m : Fin r → ℤ, ‖comb f (fun k => (m k : ℝ)) z‖ / d.A.h z ^ n ≤
      c * Real.sqrt ((fun k => (m k : ℝ)) ⬝ᵥ
        (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ fun k => (m k : ℝ))) := by
    intro m
    rw [comb_int, ← blockL2Norm_sum_eq_sqrt_gram d n f hf m]
    exact hsup _ (isMultiHomog_zsum f m hf) z hz
  have hrat : ∀ q : Fin r → ℚ, ‖comb f (fun k => (q k : ℝ)) z‖ / d.A.h z ^ n ≤
      c * Real.sqrt ((fun k => (q k : ℝ)) ⬝ᵥ
        (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ fun k => (q k : ℝ))) := by
    intro q
    set N : ℕ := ∏ k, (q k).den with hNdef
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Finset.prod_pos fun k _ => (q k).den_pos)
    set m : Fin r → ℤ := fun k => (q k).num * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℤ) with hmdef
    have hm : (fun k => (q k : ℝ)) = (1 / (N : ℝ)) • fun k => (m k : ℝ) := by
      funext k
      have h1 : ((q k : ℚ) : ℝ) * ((q k).den : ℝ) = ((q k).num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num (q k)
      have h2 : (N : ℝ) = ((q k).den : ℝ) * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℝ) := by
        rw [hNdef, ← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ k)]
        push_cast
        rfl
      simp only [Pi.smul_apply, smul_eq_mul, hmdef]
      push_cast
      rw [← h1, h2]
      have hd : ((q k).den : ℝ) ≠ 0 := by exact_mod_cast (q k).den_nz
      have hp : ∏ j ∈ Finset.univ.erase k, ((q j).den : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (q j).den_nz
      field_simp
    set t : ℝ := 1 / (N : ℝ)
    have ht : 0 < t := by positivity
    rw [hm, comb_smul, quad_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, norm_mul,
      Complex.norm_of_nonneg ht.le, mul_div_assoc]
    calc t * (‖comb f (fun k => (m k : ℝ)) z‖ / d.A.h z ^ n)
        ≤ t * (c * Real.sqrt ((fun k => (m k : ℝ)) ⬝ᵥ
          (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ fun k => (m k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hint m) ht.le
      _ = _ := by ring
  have hd : DenseRange (fun q : Fin r → ℚ => fun k => (q k : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on a ?_ hrat
  exact isClosed_le ((continuous_norm.comp (continuous_comb f z)).div_const _)
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_quad _)))
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
