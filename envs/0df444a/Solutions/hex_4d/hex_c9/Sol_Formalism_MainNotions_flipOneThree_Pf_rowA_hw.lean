-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rowA_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:43.608655+00:00
-- url     : https://prove2.me/submissions/e69dd129-62a7-45b4-bfff-a1de70e8937f

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_8e.hex_ec.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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


section
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
section Data
variable (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
  (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl))
  (hmid : ∀ i : Fin (mm + 1 + 1), 0 < i.val → i.val < mm + 1 → |lam i| ≤ ccl)
end Data
private theorem rowA_zero_lemma {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (d : ℕ) :
    RowA a (0 : MvPolynomial (Fin k × Fin n) K) d := by
  intro u hu
  simp at hu
private theorem rowA_C_lemma_2 {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (c : K) :
    RowA a (C c : MvPolynomial (Fin k × Fin n) K) 0 := by
  intro u hu
  rw [coeff_C] at hu
  split_ifs at hu with h
  · subst h
    simp [rowDeg]
  · exact absurd rfl hu
private theorem rowA_X_lemma_3 {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (v : Fin k × Fin n) :
    RowA a (X v : MvPolynomial (Fin k × Fin n) K) (if v.1 = a then 1 else 0) := by
  intro u hu
  rw [coeff_X'] at hu
  split_ifs at hu with h
  · subst h
    obtain ⟨b, t⟩ := v
    by_cases hb : b = a
    · subst hb
      simp [rowDeg, Finsupp.single_apply, Prod.mk.injEq]
    · simp [rowDeg, Finsupp.single_apply, Prod.mk.injEq, hb]
  · exact absurd rfl hu
private theorem rowA_add_lemma_4 {K : Type} [CommRing K] {k n : ℕ} (a : Fin k)
    (f g : MvPolynomial (Fin k × Fin n) K) (d : ℕ) (hf : RowA a f d) (hg : RowA a g d) :
    RowA a (f + g) d := by
  intro u hu
  rw [coeff_add] at hu
  by_cases h : coeff u f = 0
  · rw [h, zero_add] at hu
    exact hg u hu
  · exact hf u h
private theorem rowA_sum_lemma_5 {K : Type} [CommRing K] {k n : ℕ} {ι : Type} (a : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k × Fin n) K) (d : ℕ) (hf : ∀ i ∈ s, RowA a (f i) d) :
    RowA a (∑ i ∈ s, f i) d :=
  Finset.sum_induction f (fun g => RowA a g d) (fun g h hg hh => rowA_add_lemma_4 a g h d hg hh)
    (rowA_zero_lemma a d) hf
private theorem rowA_prod_lemma_6 {K : Type} [CommRing K] {k n : ℕ} {ι : Type} (a : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k × Fin n) K) (d : ι → ℕ) (hf : ∀ i ∈ s, RowA a (f i) (d i)) :
    RowA a (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using rowA_C_lemma_2 (K := K) (n := n) a 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact rowA_mul a _ _ _ _ (hf i (Finset.mem_cons_self i s)) (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))
private theorem rowA_pow_lemma_7 {K : Type} [CommRing K] {k n : ℕ} (a : Fin k)
    (f : MvPolynomial (Fin k × Fin n) K) (d m : ℕ) (hf : RowA a f d) : RowA a (f ^ m) (m * d) := by
  induction m with
  | zero => simpa using rowA_C_lemma_2 (K := K) (n := n) a 1
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact rowA_mul a _ _ _ _ ih hf
private theorem rowA_minor_lemma_8 (K : Type) [CommRing K] {k : ℕ} (a : Fin k) (s : ℕ) (hr hn : s ≤ k) :
    RowA a (lpMinor K s hr hn) (∑ p : Fin s, if Fin.castLE hr p = a then 1 else 0) := by
  unfold lpMinor
  rw [Matrix.det_apply']
  apply rowA_sum_lemma_5
  intro σ _
  have hσ : (∑ p : Fin s, if Fin.castLE hr p = a then 1 else 0) =
      0 + ∑ i : Fin s, if Fin.castLE hr (σ i) = a then 1 else 0 := by
    rw [zero_add]
    exact (Equiv.sum_comp σ (fun p => if Fin.castLE hr p = a then 1 else 0)).symm
  rw [hσ]
  apply rowA_mul
  · rw [← map_intCast (C : K →+* MvPolynomial (Fin k × Fin k) K)]
    exact rowA_C_lemma_2 a _
  · apply rowA_prod_lemma_6
    intro i _
    exact rowA_X_lemma_3 a _
private theorem cnt_lemma_9 {k : ℕ} (a : Fin k) (s : ℕ) (hr : s ≤ k) :
    (∑ p : Fin s, if Fin.castLE hr p = a then 1 else 0) = if a.val < s then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.val, h⟩]
    · simp [Fin.ext_iff]
    · intro b _ hb
      rw [if_neg]
      intro hc
      apply hb
      ext
      have := congrArg Fin.val hc
      simpa using this
    · simp
  · apply Finset.sum_eq_zero
    intro p _
    have hp := p.isLt
    rw [if_neg]
    intro hc
    have := congrArg Fin.val hc
    simp at this
    omega
private theorem tele_lemma_10 {k : ℕ} (ν : Fin k → ℕ) (hν : Antitone ν) (a : Fin k) :
    ν a = ∑ s : Fin k, (ν s - nuNext ν s) * (if a.val < s.val + 1 then 1 else 0) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun n => if h : n < k then ν ⟨n, h⟩ else 0 := ⟨_, rfl⟩
  have hgν : ∀ s : Fin k, ν s = g s.val := fun s => by simp [hg, s.isLt]
  have hgn : ∀ s : Fin k, nuNext ν s = g (s.val + 1) := fun s => by simp only [nuNext, hg]
  have hanti : ∀ m n, m ≤ n → g n ≤ g m := by
    intro m n hmn
    simp only [hg]
    split_ifs <;> first | exact hν (Fin.mk_le_mk.mpr hmn) | omega | exact Nat.zero_le _
  have key : ∀ n, n ≤ k → (∑ i ∈ Finset.range n, (g i - g (i + 1)) * (if a.val < i + 1 then 1 else 0)) =
      if a.val < n then g a.val - g n else 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := hanti n (n + 1) (by omega)
      have h2 := hanti a.val n
      by_cases ha : a.val < n
      · have h3 := h2 (le_of_lt ha)
        have ha' : a.val < n + 1 := by omega
        simp only [if_pos ha, if_pos ha']
        omega
      · by_cases hb : a.val = n
        · have ha' : a.val < n + 1 := by omega
          simp only [if_neg ha, if_pos ha']
          rw [hb]
          omega
        · have ha' : ¬ a.val < n + 1 := by omega
          simp only [if_neg ha, if_neg ha']
          omega
  have hk := key k le_rfl
  rw [if_pos a.isLt] at hk
  have hgk : g k = 0 := by simp [hg]
  rw [hgk, Nat.sub_zero] at hk
  rw [hgν a, ← hk, ← Fin.sum_univ_eq_sum_range (fun i => (g i - g (i + 1)) * (if a.val < i + 1 then 1 else 0)) k]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  show (g s.val - g (s.val + 1)) * _ = _
  rw [hgν s, hgn s]
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Type) [CommRing K] (k : ℕ) (ν : Fin k → ℕ) (hν : Antitone ν) (a : Fin k) :
    RowA a (hw K (le_refl k) ν) (ν a) := by
  rw [tele_lemma_10 ν hν a]
  unfold hw
  apply rowA_prod_lemma_6
  intro s _
  have hm := rowA_minor_lemma_8 K a (s.val + 1) s.isLt s.isLt
  rw [cnt_lemma_9] at hm
  exact rowA_pow_lemma_7 a _ _ _ hm
end Formalism.MainNotions.flipOneThree.Pf
