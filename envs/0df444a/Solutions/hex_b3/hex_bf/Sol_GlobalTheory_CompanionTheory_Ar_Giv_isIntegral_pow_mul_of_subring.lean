-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.isIntegral_pow_mul_of_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:55.037125+00:00
-- url     : https://prove2.me/submissions/af952543-4237-4dd4-afd6-1d1d837ae2f7

import Mathlib
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormFormGaussBoundHolds
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c1.hex_e3.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_sup
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {A Ω : Type*} [CommRing A] [CommRing Ω] [Algebra A Ω] (R : Subring Ω)
    (w : Ω) (hw : ∃ r, algebraMap A Ω r = w)
    (hR : ∀ a ∈ R, ∃ e : ℕ, ∃ r : A, algebraMap A Ω r = w ^ e * a) {u : Ω} (hu : IsIntegral R u) :
    ∃ e : ℕ, IsIntegral A (w ^ e * u) := by
  classical
  obtain ⟨Q, hQm, hQ⟩ := hu
  obtain ⟨r0, hr0⟩ := hw
  have hcommon : ∃ e : ℕ, ∀ k, ∃ r : A, algebraMap A Ω r = w ^ e * (Q.coeff k : Ω) := by
    choose ef rf hf using fun k => hR _ (Q.coeff k).2
    refine ⟨(Finset.range (Q.natDegree + 1)).sup ef, fun k => ?_⟩
    by_cases hk : k ∈ Finset.range (Q.natDegree + 1)
    · have hle := Finset.le_sup (f := ef) hk
      refine ⟨r0 ^ ((Finset.range (Q.natDegree + 1)).sup ef - ef k) * rf k, ?_⟩
      rw [map_mul, map_pow, hr0, hf, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · have : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simpa [Nat.lt_succ_iff] using hk)
      exact ⟨0, by simp [this]⟩
  obtain ⟨e, he⟩ := hcommon
  refine ⟨e, ?_⟩
  have hQ'm : (Q.map (algebraMap R Ω)).Monic := hQm.map _
  have hl : (Q.map (algebraMap R Ω)).scaleRoots (w ^ e) ∈ Polynomial.lifts (algebraMap A Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map]
    rcases lt_trichotomy k (Q.map (algebraMap R Ω)).natDegree with h | h | h
    · obtain ⟨r, hr⟩ := he k
      refine ⟨r0 ^ (e * ((Q.map (algebraMap R Ω)).natDegree - k - 1)) * r, ?_⟩
      have h1 : (Q.map (algebraMap R Ω)).natDegree - k = ((Q.map (algebraMap R Ω)).natDegree - k - 1) + 1 := by
        omega
      rw [map_mul, map_pow, hr0, hr]
      conv_rhs => rw [h1]
      rw [pow_succ, ← pow_mul]
      show _ = (Q.coeff k : Ω) * _
      ring
    · have h2 : algebraMap R Ω (Q.coeff k) = 1 := by
        rw [← Polynomial.coeff_map, h]
        exact hQ'm.coeff_natDegree
      exact ⟨1, by rw [h2, h]; simp⟩
    · have h2 : algebraMap R Ω (Q.coeff k) = 0 := by
        rw [← Polynomial.coeff_map]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt h
      exact ⟨0, by rw [h2]; simp⟩
  obtain ⟨Q', hQ', -, hQ'mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (Polynomial.monic_scaleRoots_iff _ |>.mpr hQ'm)
  refine ⟨Q', hQ'mon, ?_⟩
  rw [← Polynomial.eval_map, hQ']
  have h3 : Polynomial.eval₂ (RingHom.id Ω) u (Q.map (algebraMap R Ω)) = 0 := by
    rw [Polynomial.eval₂_map]
    exact hQ
  have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id Ω) (s := w ^ e) h3
  simpa [Polynomial.eval₂_id] using this
end GlobalTheory.CompanionTheory.Ar.Giv
