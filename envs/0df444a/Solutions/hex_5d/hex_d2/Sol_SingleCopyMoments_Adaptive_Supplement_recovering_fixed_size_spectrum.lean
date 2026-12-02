-- Prove2me | solution 1 for SingleCopyMoments.Adaptive.Supplement.recovering_fixed_size_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:21:55.233348+00:00
-- url     : https://prove2.me/submissions/5dbe7113-f11b-4fe1-b85c-9177c1d3611f

import Mathlib
import Definitions.hex_4d.hex_f2.Def_SingleCopyMoments_Adaptive_Supplement_Spectra

section
open Finset MvPolynomial

namespace SCM.Dev.Esymm

lemma aeval_psum {r : ℕ} (z : Fin r → ℝ) (n : ℕ) :
    aeval z (psum (Fin r) ℝ n) = ∑ i, z i ^ n := by
  simp [psum]

lemma esymm_eq_of_psum {r : ℕ} (x y : Fin r → ℝ)
    (h : ∀ j, 1 ≤ j → j ≤ r → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ k, k ≤ r → (univ.val.map x).esymm k = (univ.val.map y).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Multiset.esymm]
    · have key : ∀ z : Fin r → ℝ, (k : ℝ) * (univ.val.map z).esymm k =
          (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
            (-1) ^ a.1 * (univ.val.map z).esymm a.1 * ∑ i, z i ^ a.2 := by
        intro z
        have := congrArg (aeval z) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℝ k)
        simpa [map_mul, map_sum, aeval_esymm_eq_multiset_esymm, aeval_psum] using this
      have hx := key x
      have hy := key y
      have hsum : ∑ a ∈ antidiagonal k with a.1 < k,
            (-1 : ℝ) ^ a.1 * (univ.val.map x).esymm a.1 * ∑ i, x i ^ a.2 =
          ∑ a ∈ antidiagonal k with a.1 < k,
            (-1 : ℝ) ^ a.1 * (univ.val.map y).esymm a.1 * ∑ i, y i ^ a.2 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega)]
        have : a.2 ≠ 0 := by omega
        rw [h a.2 (by omega) (by omega)]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      apply mul_left_cancel₀ hk0
      rw [hx, hy, hsum]

lemma eq_of_psum {r : ℕ} (x y : Fin r → ℝ)
    (h : ∀ j, 1 ≤ j → j ≤ r → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    (univ.val.map x) = (univ.val.map y) := by
  have he := esymm_eq_of_psum x y h
  have hp : ((univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by simp at hj; omega)]
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

end SCM.Dev.Esymm
end

section
open Finset

namespace SCM.Dev.Spec
open SingleCopyMoments.Adaptive.Supplement

lemma eq_of_antitone {r : ℕ} (x y : Fin r → ℝ) (hx : Antitone x) (hy : Antitone y)
    (h : (univ.val.map x) = (univ.val.map y)) : x = y := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  have h1 : (List.ofFn x).Pairwise (· ≥ ·) := List.pairwise_ofFn.2 (fun i j hij => hx hij.le)
  have h2 : (List.ofFn y).Pairwise (· ≥ ·) := List.pairwise_ofFn.2 (fun i j hij => hy hij.le)
  have := List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) h1 h2 h
  exact List.ofFn_injective this

lemma inj {r : ℕ} (lam mu : SortedProbVec r)
    (h : ∀ j ∈ Finset.Icc 2 r, powerSumVector lam j = powerSumVector mu j) : lam = mu := by
  apply Subtype.ext
  apply eq_of_antitone _ _ lam.2.1 mu.2.1
  apply SCM.Dev.Esymm.eq_of_psum
  intro j hj1 hjr
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
  · simp [lam.2.2.2, mu.2.2.2]
  · exact h j (by simp; omega)

lemma isCompact_sorted (r : ℕ) :
    IsCompact {x : Fin r → ℝ | Antitone x ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin r => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : Fin r → ℝ | Antitone x} := by
      have : {x : Fin r → ℝ | Antitone x} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x j ≤ x i} := by
        ext x; simp [Antitone]
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply j) (continuous_apply i)
    have h2 : IsClosed {x : Fin r → ℝ | ∀ i, 0 ≤ x i} :=
      by
        have : {x : Fin r → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext x; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h3 : IsClosed {x : Fin r → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro x ⟨_, h0, hs⟩ i _
    refine ⟨h0 i, ?_⟩
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      _ = 1 := hs

instance (r : ℕ) : CompactSpace (SortedProbVec r) :=
  isCompact_iff_compactSpace.mp (isCompact_sorted r)

theorem main (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ lam mu : SortedProbVec r,
      (∀ j ∈ Finset.Icc 2 r, |powerSumVector lam j - powerSumVector mu j| < δ) →
      l1Distance lam.val mu.val < ε := by
  classical
  have h1 : ∀ i, Continuous fun p : SortedProbVec r × SortedProbVec r => p.1.val i :=
    fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : ∀ i, Continuous fun p : SortedProbVec r × SortedProbVec r => p.2.val i :=
    fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  let F : SortedProbVec r × SortedProbVec r → ℝ := fun p =>
    ∑ j ∈ Finset.Icc 2 r, |powerSumVector p.1 j - powerSumVector p.2 j|
  have hFc : Continuous F := by
    unfold F powerSumVector
    refine continuous_finsetSum _ fun j _ => ?_
    refine Continuous.abs (Continuous.sub ?_ ?_)
    · exact continuous_finsetSum _ fun i _ => (h1 i).pow j
    · exact continuous_finsetSum _ fun i _ => (h2 i).pow j
  let G : SortedProbVec r × SortedProbVec r → ℝ := fun p => l1Distance p.1.val p.2.val
  have hGc : Continuous G := by
    unfold G l1Distance
    exact continuous_finsetSum _ fun i _ => Continuous.abs ((h1 i).sub (h2 i))
  let A : Set (SortedProbVec r × SortedProbVec r) := {p | ε ≤ G p}
  have hAc : IsCompact A := (isClosed_le continuous_const hGc).isCompact
  by_cases hA : A.Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := hAc.exists_isMinOn hA hFc.continuousOn
    have hF0 : 0 < F p0 := by
      have hnn : 0 ≤ F p0 := Finset.sum_nonneg fun j _ => abs_nonneg _
      rcases hnn.lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).1 h.symm
        have : p0.1 = p0.2 := inj _ _ (fun j hj => by
          have := hz j hj
          rw [abs_eq_zero, sub_eq_zero] at this
          exact this)
        have h2 : G p0 = 0 := by
          simp only [G, l1Distance, this]; simp
        have h3 : ε ≤ G p0 := hp0
        linarith
    refine ⟨F p0 / r, by positivity, fun lam mu hlt => ?_⟩
    by_contra hnot
    have hmem : (lam, mu) ∈ A := not_lt.1 hnot
    have h1 : F p0 ≤ F (lam, mu) := hmin hmem
    have h2 : F (lam, mu) < ∑ j ∈ Finset.Icc 2 r, F p0 / r := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨2, by simp; omega⟩
      · exact hlt
    have h3 : ∑ j ∈ Finset.Icc 2 r, F p0 / (r : ℝ) = ((r - 1 : ℕ) : ℝ) * (F p0 / r) := by
      simp
    have h4 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
    have h5 : ((r - 1 : ℕ) : ℝ) * (F p0 / r) ≤ r * (F p0 / r) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : (r : ℝ) * (F p0 / r) = F p0 := by field_simp
    linarith
  · refine ⟨1, one_pos, fun lam mu _ => ?_⟩
    by_contra hnot
    exact hA ⟨(lam, mu), not_lt.1 hnot⟩

end SCM.Dev.Spec
end

section
open SingleCopyMoments.Adaptive.Supplement

namespace SCM

theorem chk_recovering_fixed_size_spectrum (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ lam mu : SortedProbVec r,
      (∀ j ∈ Finset.Icc 2 r, |powerSumVector lam j - powerSumVector mu j| < δ) →
      l1Distance lam.val mu.val < ε := SCM.Dev.Spec.main r hr ε hε

end SCM
end

theorem solution : type_of% @SCM.chk_recovering_fixed_size_spectrum := @SCM.chk_recovering_fixed_size_spectrum
