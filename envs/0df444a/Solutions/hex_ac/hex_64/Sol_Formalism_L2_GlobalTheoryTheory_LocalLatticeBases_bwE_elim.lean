-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:16:18.892943+00:00
-- url     : https://prove2.me/submissions/9c3cad50-662b-40f6-a98f-a0a1327fa30c

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Theorems.hex_62.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_one
import Theorems.hex_c9.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_add
import Theorems.hex_91.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_sub
import Theorems.hex_0e.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_mul
import Theorems.hex_9d.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_single
import Theorems.hex_85.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_sum
import Theorems.hex_df.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_gen_mem
import Theorems.hex_b4.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_sum_mem
import Theorems.hex_db.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_single_mul_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hL : bwE_Loc O) (M : Matrix (Fin r) (Fin r) ℂ) (hM : bwE_Int O M)
    (hinv : ∃ M', bwE_Int O M' ∧ M' * M = 1) : M ∈ bwA_EO O r := by
  suffices H : ∀ d k, k + d = r → ∀ M : Matrix (Fin r) (Fin r) ℂ, bwE_Int O M →
      (∃ M', bwE_Int O M' ∧ M' * M = 1) →
      (∀ c : Fin r, c.val < k → ∀ a, M a c = if a = c then 1 else 0) → M ∈ bwA_EO O r from
    H r 0 (by omega) M hM hinv (fun c hc => absurd hc (Nat.not_lt_zero _))
  intro d
  induction d with
  | zero =>
    intro k hk M _ _ hc
    have e : M = 1 := by
      ext a c; rw [hc c (by omega) a, Matrix.one_apply]
    rw [e]; exact (bwA_EO O r).one_mem
  | succ d ih =>
    intro k hk M hM hinv hc
    obtain ⟨M', hM', hM'M⟩ := hinv
    have hkr : k < r := by omega
    set kk : Fin r := ⟨k, hkr⟩ with hkk
    have hne : ∀ c : Fin r, c.val < k → kk ≠ c := fun c hcl h => by
      rw [← h] at hcl; exact lt_irrefl _ hcl
    have hrow : ∀ c : Fin r, c.val < k → M' kk c = 0 := by
      intro c hcl
      have h1 := congrFun (congrFun hM'M kk) c
      rw [Matrix.mul_apply, Matrix.one_apply, if_neg (hne c hcl)] at h1
      rw [← h1, Finset.sum_eq_single c]
      · rw [hc c hcl c, if_pos rfl, mul_one]
      · intro b _ hb; rw [hc c hcl b, if_neg hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i.val), M' kk i * M i kk = 1 := by
      have h1 := congrFun (congrFun hM'M kk) kk
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_filter, ← h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with h
      · rfl
      · rw [hrow i (by omega), zero_mul]
    obtain ⟨i₀, hi₀s, y, hyO, hy⟩ := hL r _ (fun i => M' kk i) (fun i => M i kk) (fun i => hM' kk i)
      (fun i => hM i kk) hsum
    have hi₀ : k ≤ i₀.val := (Finset.mem_filter.1 hi₀s).2
    have hMkc : ∀ c : Fin r, c.val < k → M kk c = 0 := fun c hcl => by rw [hc c hcl kk, if_neg (hne c hcl)]
    have hMi₀c : ∀ c : Fin r, c.val < k → M i₀ c = 0 := fun c hcl => by
      rw [hc c hcl i₀, if_neg]; intro h; rw [h] at hi₀; omega
    obtain ⟨G, G', hGI, hG', hG'I, hG'G, hA1, hAc⟩ : ∃ G G' : Matrix (Fin r) (Fin r) ℂ, bwE_Int O G ∧
        G' ∈ bwA_EO O r ∧ bwE_Int O G' ∧ G' * G = 1 ∧ (G * M) kk kk = 1 ∧
        ∀ c : Fin r, c.val < k → ∀ a, (G * M) a c = M a c := by
      by_cases h : i₀ = kk
      · rw [h] at hy
        refine ⟨1 + Matrix.single kk kk (y - 1), 1 + Matrix.single kk kk (M kk kk - 1),
          bwE_Int_add bwE_Int_one (bwE_Int_single _ _ (O.sub_mem hyO O.one_mem)),
          bwE_gen_mem _ _ (O.sub_mem (hM kk kk) O.one_mem),
          bwE_Int_add bwE_Int_one (bwE_Int_single _ _ (O.sub_mem (hM kk kk) O.one_mem)), ?_, ?_, ?_⟩
        · rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_same, add_assoc,
            ← Matrix.single_add, ← Matrix.single_add]
          have e : y - 1 + (M kk kk - 1 + (M kk kk - 1) * (y - 1)) = 0 := by linear_combination hy
          rw [e, Matrix.single_zero, add_zero]
        · rw [add_mul, one_mul, Matrix.add_apply, bwE_single_mul_apply, if_pos rfl]
          linear_combination hy
        · intro c hcl a
          rw [add_mul, one_mul, Matrix.add_apply, bwE_single_mul_apply, hMkc c hcl, mul_zero]
          split_ifs <;> simp
      · refine ⟨1 + Matrix.single kk i₀ ((1 - M kk kk) * y), 1 + Matrix.single kk i₀ (-((1 - M kk kk) * y)),
          bwE_Int_add bwE_Int_one (bwE_Int_single _ _ (O.mul_mem (O.sub_mem O.one_mem (hM kk kk)) hyO)),
          bwE_gen_mem _ _ (O.neg_mem (O.mul_mem (O.sub_mem O.one_mem (hM kk kk)) hyO)),
          bwE_Int_add bwE_Int_one (bwE_Int_single _ _ (O.neg_mem (O.mul_mem (O.sub_mem O.one_mem (hM kk kk)) hyO))),
          ?_, ?_, ?_⟩
        · rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h, add_zero, add_assoc,
            ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
        · rw [add_mul, one_mul, Matrix.add_apply, bwE_single_mul_apply, if_pos rfl]
          linear_combination (1 - M kk kk) * hy
        · intro c hcl a
          rw [add_mul, one_mul, Matrix.add_apply, bwE_single_mul_apply, hMi₀c c hcl, mul_zero]
          split_ifs <;> simp
    set A := G * M with hAdef
    have hAI : bwE_Int O A := bwE_Int_mul hGI hM
    set X : Matrix (Fin r) (Fin r) ℂ := ∑ i ∈ Finset.univ.erase kk, Matrix.single i kk (A i kk) with hX
    have hXX0 : ∀ i ∈ Finset.univ.erase kk, ∀ i' ∈ Finset.univ.erase kk,
        Matrix.single i kk (A i kk) * Matrix.single i' kk (A i' kk) = 0 := fun i _ i' hi' =>
      Matrix.single_mul_single_of_ne _ _ _ _ (Finset.ne_of_mem_erase hi').symm _
    have hXX : X * X = 0 := by
      rw [hX, Finset.sum_mul_sum]
      exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun i' hi' => hXX0 i hi i' hi'))
    have hXI : bwE_Int O X := bwE_Int_sum _ _ (fun i _ => bwE_Int_single _ _ (hAI i kk))
    have hXE : 1 + X ∈ bwA_EO O r := bwE_sum_mem _ _ (fun i _ => bwE_gen_mem _ _ (hAI i kk)) hXX0
    have hXmul : ∀ a b, (X * A) a b = if a ∈ Finset.univ.erase kk then A a kk * A kk b else 0 := by
      intro a b
      rw [hX, Finset.sum_mul, Matrix.sum_apply]
      simp_rw [bwE_single_mul_apply]
      rw [Finset.sum_ite_eq]
    have h1X : (1 + X) * (1 - X) = 1 := by
      rw [mul_sub, mul_one, add_mul, one_mul, hXX]; abel
    set C := (1 - X) * A with hCdef
    have hCe : ∀ a b, C a b = A a b - if a ∈ Finset.univ.erase kk then A a kk * A kk b else 0 := by
      intro a b; rw [hCdef, sub_mul, one_mul, Matrix.sub_apply, hXmul]
    have hCI : bwE_Int O C := bwE_Int_mul (bwE_Int_sub bwE_Int_one hXI) hAI
    have hCinv : ∃ M'', bwE_Int O M'' ∧ M'' * C = 1 := by
      refine ⟨M' * G' * (1 + X), bwE_Int_mul (bwE_Int_mul hM' hG'I) (bwE_Int_add bwE_Int_one hXI), ?_⟩
      calc M' * G' * (1 + X) * C = M' * (G' * (((1 + X) * (1 - X)) * (G * M))) := by
            rw [hCdef, hAdef]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1X, Matrix.one_mul, ← Matrix.mul_assoc G', hG'G, Matrix.one_mul, hM'M]
    have hAkc : ∀ c : Fin r, c.val < k → A kk c = 0 := fun c hcl => by rw [hAc c hcl, hMkc c hcl]
    have hCc : ∀ c : Fin r, c.val < k + 1 → ∀ a, C a c = if a = c then 1 else 0 := by
      intro c hcl a
      rw [hCe]
      by_cases hck : c.val < k
      · rw [hAkc c hck, mul_zero, ite_self, sub_zero, hAc c hck, hc c hck]
      · have e : c = kk := Fin.ext (by rw [hkk]; simp only; omega)
        subst e
        by_cases ha : a = kk
        · subst ha; simp [hA1]
        · have : a ∈ Finset.univ.erase kk := Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩
          rw [if_pos this, hA1, mul_one, sub_self, if_neg ha]
    have hCE := ih (k + 1) (by omega) C hCI hCinv hCc
    have eM : M = G' * ((1 + X) * C) := by
      rw [hCdef, ← Matrix.mul_assoc (1 + X), h1X, Matrix.one_mul, hAdef, ← Matrix.mul_assoc, hG'G, Matrix.one_mul]
    rw [eM]
    exact (bwA_EO O r).mul_mem hG' ((bwA_EO O r).mul_mem hXE hCE)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
