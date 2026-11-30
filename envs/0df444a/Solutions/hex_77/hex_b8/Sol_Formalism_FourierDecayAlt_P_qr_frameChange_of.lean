-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_frameChange_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:17.521+00:00
-- url     : https://prove2.me/submissions/6be3fb63-2930-4a22-80dd-e6172587d140

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Theorems.hex_17.hex_4b.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_herm_lsum
import Theorems.hex_c2.hex_fc.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_herm_rsum
import Theorems.hex_94.hex_fd.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete0
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_f6.hex_b8.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_ec_sum
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_star
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_91.hex_f7.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_star
import Theorems.hex_f8.hex_a0.Thm_Formalism_FourierDecayAlt_P_contractions_covariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.EcLie → Formalism.FourierDecayAlt.Qr.FrameGl → Formalism.FourierDecayAlt.Qr.FrameChange := by
  intro hEc hFG W _ _ _ n r z e π Bs Bs' hz hT he hez hee hπ hB hB' w
  have hB1 := HermitianFormSums.frame_sub hB
  have hB1' := HermitianFormSums.frame_sub hB'
  set C : Fin (n + 1) → Fin (2 * r + (n + 1) + 1) → ℂ :=
    Fin.snoc (α := fun _ => Fin (2 * r + (n + 1) + 1) → ℂ) Bs' e with hCdef
  have hCc : ∀ a : Fin n, C a.castSucc = Bs' a := fun a => by rw [hCdef, Fin.snoc_castSucc]
  have hCl : C (Fin.last n) = e := by rw [hCdef, Fin.snoc_last]
  have hBe : ∀ a, herm (Hpk (n + 1) r) (Bs' a) e = 0 := fun a => hB'.2.2 a e (by simp)
  have heB : ∀ a, herm (Hpk (n + 1) r) e (Bs' a) = 0 := fun a => by
    rw [← Qx2.herm_star, hBe, star_zero]
  have hC : IsFrameOf (n + 1) r [z] C := by
    refine ⟨fun a => ?_, fun a b => ?_, fun a v hv => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [hCl]; exact he
      · rw [hCc]; exact hB'.1 a
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · refine Fin.lastCases ?_ (fun b => ?_) b
        · rw [hCl, hee, if_pos rfl]
        · rw [hCl, hCc, heB, if_neg (Fin.castSucc_lt_last b).ne']
      · refine Fin.lastCases ?_ (fun b => ?_) b
        · rw [hCl, hCc, hBe, if_neg (Fin.castSucc_lt_last a).ne]
        · rw [hCc, hCc, hB'.2.1]
          simp only [Fin.castSucc_inj]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [hCl]; exact hez
      · rw [hCc]; exact hB'.2.2 a v (by simp)
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun c a => herm (Hpk (n + 1) r) (Bs a) (Bs' c) with hP
  set Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun b d => herm (Hpk (n + 1) r) (Bs' d) (Bs b) with hQ
  have hexp : ∀ a, Bs a = ∑ c, P c a • Bs' c := by
    intro a
    have h := HermitianFormSums.complete0 hz (HermitianFormSums.hzz hT) hC (hB.1 a) (hB.2.2 a z (by simp))
    rw [Fin.sum_univ_castSucc, hCl, hB.2.2 a e (by simp), zero_smul, add_zero] at h
    simp only [hCc] at h
    exact h
  have hQP : Q * P = 1 := by
    ext b a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : herm (Hpk (n + 1) r) (Bs a) (Bs b) = herm (Hpk (n + 1) r) (∑ c, P c a • Bs' c) (Bs b) := by
      rw [← hexp a]
    rw [HermitianFormSums.herm_lsum, hB.2.1] at h1
    rw [show (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 by simp only [eq_comm], h1]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hQ, Matrix.of_apply]
    ring
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hunit : ∀ a b, unitB (Hpk (n + 1) r) Bs a b =
      ∑ x ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
        (P x.1 a * Q b x.2) • unitB (Hpk (n + 1) r) Bs' x.1 x.2 := by
    intro a b
    rw [Finset.sum_product]
    ext p q
    have h1 : Bs a p = ∑ c, P c a * Bs' c p := by
      have := congrFun (hexp a) p
      rw [Finset.sum_apply] at this
      exact this
    have h2 : herm (Hpk (n + 1) r) (bvec q) (Bs b) = ∑ d, Q b d * herm (Hpk (n + 1) r) (bvec q) (Bs' d) := by
      have h3 : herm (Hpk (n + 1) r) (bvec q) (Bs b) = herm (Hpk (n + 1) r) (bvec q) (∑ d, P d b • Bs' d) := by
        rw [← hexp b]
      rw [h3, HermitianFormSums.herm_rsum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [hP, hQ, Matrix.of_apply, Qx2.herm_star]
    simp only [Matrix.sum_apply, Matrix.smul_apply, unitB, Matrix.of_apply, smul_eq_mul]
    rw [h1, h2, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hEB : EB π Bs = Econj (EB π Bs') P Q := by
    funext a b
    unfold EB Econj
    rw [hunit a b, (HermitianFormSums.ec_sum hEc hπ _ _ (fun x : Fin n × Fin n => unitB (Hpk (n + 1) r) Bs' x.1 x.2)
      (fun x => QrD.frame_lie hB1' x.1 x.2) _ (QrD.frame_lie hB1' a a)).2, Finset.sum_product]
    ext v
    simp
  rw [hEB]
  exact ((contractions_covariant (Module.End ℂ W) n (EB π Bs') P Q
    (hFG W (n + 1) r n z π Bs' hπ hB1').1 hQP hPQ w 0 0 0 0).1)
end Formalism.FourierDecayAlt.P
