-- Prove2me | solution 1 for ssc_ham_boundary_sparsification
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:06.745323+00:00
-- url     : https://prove2.me/submissions/ca5b3443-959d-4075-81ef-5ef2969a2b6b

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Theorems.hex_84.hex_b5.Thm_ssc_ham_small_partial_matchings
import Theorems.hex_55.hex_2a.Thm_ssc_ham_choose_bound
import Theorems.hex_fc.hex_f2.Thm_ssc_ham_boundary_representative
import Theorems.hex_49.hex_b5.Thm_ssc_ham_boundary_downward
import Theorems.hex_e5.hex_66.Thm_ssc_container_cover
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Ssc Ssc.HamCuts

theorem solution {m n ell : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<ell) (half : ell≤n/2) :
    let d := 4*(Real.exp 1*n/ell)^2
    ∃ K : Family m, (K.card : ℝ)<d^ell ∧
      (∀ C∈K, C⊆G ∧ (C.card : ℝ)<2*ell*d) ∧
      ∀ (R : EdgeRelation (Fin n)) (S : Finset (Fin m)), Valid src dst G S →
        Connected root (joined (arcRelation src dst S) R) →
        ∃ C∈K, ∃ T⊆C, Valid src dst G T ∧ T.image src=S.image src ∧ T.image dst=S.image dst ∧
          Connected root (joined (arcRelation src dst T) R) ∧ T.sum indexWeight≤S.sum indexWeight := by
  classical
  dsimp only
  let x : ℝ := Real.exp 1*n/ell
  let F : Family m := Finset.univ.filter (BoundaryMinimum src dst root G)
  have memF {S : Finset (Fin m)} : S∈F ↔ BoundaryMinimum src dst root G S := by simp [F]
  have down : Downward F := fun S hs T sub => memF.mpr (ssc_ham_boundary_downward src dst root (memF.mp hs) sub)
  have hreal : (0:ℝ)<(ell:ℝ) := by exact_mod_cast pos
  have hle : ell≤n := by omega
  have exp1 : (1:ℝ)≤Real.exp 1 := Real.one_le_exp zero_le_one
  have xx : 1≤x := by
    apply (one_le_div hreal).mpr
    calc
      (ell:ℝ)≤n := by exact_mod_cast hle
      _ = 1*(n:ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right exp1 (Nat.cast_nonneg _)
  have dd : (1:ℝ)≤4*x^2 := by nlinarith [sq_nonneg (x-1)]
  have count := ssc_ham_small_partial_matchings src dst root G pos half (small F ell)
    (fun S h=>memF.mp (Finset.mem_filter.mp h).1) (fun S h=>(Finset.mem_filter.mp h).2)
  have analytic := ssc_ham_choose_bound n ell pos hle
  have bound : ((small F ell).card : ℝ)<(4*x^2)^ell := by
    calc
      _ < (n.choose ell : ℝ)^2 * 4^ell := by exact_mod_cast count
      _ ≤ (x^ell)^2 * 4^ell := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) analytic 2) (by positivity)
      _ = _ := by rw [mul_pow,←pow_mul, Nat.mul_comm ell 2,pow_mul,mul_comm]
  obtain ⟨bags,hnum,hsizes,kept⟩ := ssc_container_cover F (4*x^2) down pos dd bound
  let K := bags.image (fun C=>C∩G)
  refine ⟨K,lt_of_le_of_lt (by exact_mod_cast (Finset.card_image_le : K.card≤bags.card)) hnum,?_,?_⟩
  · rintro C h
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.inter_subset_right,lt_of_le_of_lt
      (by exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left : D∩G⊆D))) (hsizes D hd)⟩
  · intro R S v connected
    obtain ⟨T,can,ts,td,tc,tw⟩ := ssc_ham_boundary_representative src dst root G S R v connected
    obtain ⟨D,hd,hsub⟩ := kept T (memF.mpr can)
    exact ⟨D∩G,Finset.mem_image_of_mem _ hd,T,Finset.subset_inter hsub can.1.1,can.1,ts,td,tc,tw⟩
