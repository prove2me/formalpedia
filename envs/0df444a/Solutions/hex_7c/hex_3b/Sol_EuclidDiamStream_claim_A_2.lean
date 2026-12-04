-- Prove2me | solution 1 for EuclidDiamStream.claim_A_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:30:18.922844+00:00
-- url     : https://prove2.me/submissions/bb752171-7fa8-4f18-a2a0-c3baca621971

import Mathlib
import Definitions.hex_ed.hex_44.Def_EuclidDiamStream_hardDist
import Definitions.hex_23.hex_45.Def_EuclidDiamStream_IsLinearSketch
import Theorems.hex_aa.hex_7e.Thm_EuclidDiamStream_claim_A_1

section
namespace EuclidDiamStream.Dev.A2

open EuclidDiamStream
open Classical

lemma card_hamBall {d : ℕ} (x : Cube d) (τ : ℕ) :
    (hamBall x τ).card = ∑ j ∈ Finset.range (τ + 1), d.choose j := by
  have h1 : (hamBall x τ).card =
      ((Finset.range (τ+1)).biUnion
        (fun j => (Finset.univ : Finset (Fin d)).powersetCard j)).card := by
    refine Finset.card_bij' (fun z _ => Finset.univ.filter (fun i => x i ≠ z i))
      (fun S _ => fun i => if i ∈ S then !(x i) else x i) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and, ham, hammingDist] at hz
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨_, Nat.lt_succ_of_le hz, Finset.subset_univ _, rfl⟩
    · intro S hS
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard] at hS
      obtain ⟨j, hj, -, hc⟩ := hS
      simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and, ham, hammingDist]
      have : (Finset.univ.filter (fun i => x i ≠ if i ∈ S then !(x i) else x i)) = S := by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      rw [this]; omega
    · intro z _
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hx : x i <;> cases hz : z i <;> simp
    · intro S _
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
  rw [h1, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun j _ => by simp)
  · intro i _ j _ hij
    exact Finset.pairwise_disjoint_powersetCard _ hij

lemma card_hamBall_le (n : ℕ) (c : ℝ) (hd : 0 < hardDim n c) (x : Cube (hardDim n c)) :
    1 + (hamBall x (hardTau n c)).card ≤ n := by
  rw [card_hamBall]
  set S : Set ℕ := {d : ℕ | 0 < d ∧
    1 + ∑ j ∈ Finset.range (⌊(d : ℝ) / (12 * c ^ 2)⌋₊ + 1), d.choose j ≤ n} with hS
  have he : hardDim n c = sSup S := rfl
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [he, h] at hd; simp at hd
    · exact h
  have hbdd : BddAbove S := by
    by_contra h
    rw [he, Nat.sSup_of_not_bddAbove h] at hd
    exact lt_irrefl 0 hd
  have hmem := Nat.sSup_mem hne hbdd
  rw [← he] at hmem
  exact hmem.2

lemma embed_inj {d Δ : ℕ} (hΔ : 1 ≤ Δ) : Function.Injective (embed (d := d) Δ) := by
  intro a b h
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  have h1 : 1 % (Δ+1) = 1 := Nat.mod_eq_of_lt (by omega)
  unfold embed at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb, h1] at hi ⊢ <;> omega

/-- If the column of `y` is in the real span of the columns of the ball, there is a bounded
integer kernel vector with value `P` at `y`. -/
lemma witness {s d Δ k0 L : ℕ} (hΔ : 1 ≤ Δ) (hL : 1 ≤ L)
    (T : Matrix (Fin s) (Point d Δ) ℤ) (hT : ∀ i p, |T i p| ≤ (L : ℤ))
    (B : Finset (Cube d)) (hB : B.card ≤ k0) (y : Cube d) (hy : y ∉ B)
    (hspan : (fun i => (T i (embed Δ y) : ℝ)) ∈
      Submodule.span ℝ ((fun (u : Cube d) (i : Fin s) => (T i (embed Δ u) : ℝ)) '' (↑B : Set (Cube d)))) :
    ∃ z : Point d Δ → ℤ,
      z (embed Δ y) = ((k0.factorial * L ^ k0).factorial : ℤ) ∧
      (∀ p, |z p| ≤ (((k0.factorial * L ^ k0).factorial * (k0.factorial * L ^ k0) : ℕ) : ℤ)) ∧
      (∀ p, (∀ w ∈ B, p ≠ embed Δ w) → p ≠ embed Δ y → z p = 0) ∧
      T.mulVec z = 0 := by
  set D := k0.factorial * L ^ k0 with hDdef
  set P := D.factorial with hPdef
  set F : Cube d → (Fin s → ℝ) := fun u i => (T i (embed Δ u) : ℝ) with hF
  have hfin : (F '' (↑B : Set (Cube d))).Finite := B.finite_toSet.image _
  obtain ⟨g, hgmem, hgspan, hgli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (F '' (↑B : Set (Cube d)))
  revert g
  generalize Module.finrank ℝ (Submodule.span ℝ (F '' (↑B : Set (Cube d)))) = k
  intro g hgmem hgspan hgli
  have hu : ∀ j, ∃ u ∈ B, F u = g j := fun j => by
    obtain ⟨u, hu, he⟩ := hgmem j
    exact ⟨u, hu, he⟩
  choose u huB huF using hu
  have huinj : Function.Injective u := by
    intro a b h
    apply hgli.injective
    rw [← huF a, ← huF b, h]
  have hk : k ≤ k0 := by
    refine le_trans ?_ hB
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := B) u (fun j _ => huB j)
      huinj.injOn
    simpa using this
  -- the column matrix and a nonsingular square submatrix
  set A : Matrix (Fin s) (Fin k) ℝ := Matrix.of (fun i j => g j i) with hA
  have hrankA : A.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : Set.range A.col = Set.range g := rfl
    rw [this, finrank_span_eq_card hgli, Fintype.card_fin]
  have hrows : ∃ I : Fin k → Fin s, LinearIndependent ℝ (fun j => A.row (I j)) := by
    obtain ⟨h, hmem, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
    have e : Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) = k := by
      rw [← Matrix.rank_eq_finrank_span_row, hrankA]
    choose I hI using hmem
    refine ⟨fun j => I (Fin.cast e.symm j), ?_⟩
    have : (fun j => A.row (I (Fin.cast e.symm j))) = h ∘ Fin.cast e.symm := by
      funext j; exact hI _
    rw [this]
    exact hli.comp _ (Fin.cast_injective _)
  obtain ⟨I, hIli⟩ := hrows
  set Mi : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun j l => T (I j) (embed Δ (u l))) with hMi
  set MR : Matrix (Fin k) (Fin k) ℝ := Mi.map (Int.castRingHom ℝ) with hMR
  have hMRA : MR = Matrix.of (fun j l => A (I j) l) := by
    ext j l
    simp only [hMR, hMi, hA, Matrix.map_apply, Matrix.of_apply, ← huF l, hF]
    rfl
  have hdetR : MR.det ≠ 0 := by
    have h1 : LinearIndependent ℝ MR.row := by
      rw [hMRA]; exact hIli
    have h2 := Matrix.linearIndependent_rows_iff_isUnit.mp h1
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h2).ne_zero
  have hdetcast : ((Mi.det : ℤ) : ℝ) = MR.det := by
    rw [hMR]
    exact (Int.castRingHom ℝ).map_det Mi
  have hD0 : Mi.det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdetcast
    exact hdetR hdetcast.symm
  set b : Fin k → ℤ := fun j => T (I j) (embed Δ y) with hb
  set Dv : Fin k → ℤ := Mi.cramer b with hDv
  have hbound : ∀ N : Matrix (Fin k) (Fin k) ℤ, (∀ i j, |N i j| ≤ (L:ℤ)) → |N.det| ≤ (D:ℤ) := by
    intro N hN
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := N) (x := (L:ℤ)) hN
    simp only [Fintype.card_fin, nsmul_eq_mul] at this
    refine le_trans this ?_
    rw [hDdef]
    push_cast
    have h1 : (k.factorial : ℤ) ≤ (k0.factorial : ℤ) := by exact_mod_cast Nat.factorial_le hk
    have h2 : (L:ℤ)^k ≤ (L:ℤ)^k0 := pow_le_pow_right₀ (by exact_mod_cast hL) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hD0le : |Mi.det| ≤ (D:ℤ) := hbound _ (fun i j => hT _ _)
  have hDvle : ∀ l, |Dv l| ≤ (D:ℤ) := by
    intro l
    rw [hDv, Matrix.cramer_apply]
    refine hbound _ (fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split
    · exact hT _ _
    · exact hT _ _
  have hdvd : Mi.det ∣ (P:ℤ) := by
    rw [← Int.natAbs_dvd]
    apply Int.natCast_dvd_natCast.mpr
    apply Nat.dvd_factorial (Int.natAbs_pos.mpr hD0)
    have := hD0le
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  obtain ⟨q, hq⟩ := hdvd
  -- the linear relation
  have hy' : F y ∈ Submodule.span ℝ (Set.range g) := by
    rw [hgspan]; exact hspan
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy'
  have hcol : ∀ i, (T i (embed Δ y) : ℝ) = ∑ l, α l * (T i (embed Δ (u l)) : ℝ) := by
    intro i
    have := congrFun hα i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← huF, hF] at this
    exact this.symm
  have hMα : MR.mulVec α = fun j => ((b j : ℤ) : ℝ) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, hb]
    rw [hcol (I j)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_comm]
    simp [hMR, hMi]
  have hcr : ∀ l, ((Dv l : ℤ) : ℝ) = MR.det * α l := by
    intro l
    have h1 : MR.cramer (MR.mulVec α) = MR.det • α := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : ((Dv l : ℤ) : ℝ) = MR.cramer (MR.mulVec α) l := by
      rw [hMα, hDv, Matrix.cramer_apply, Matrix.cramer_apply]
      have := (Int.castRingHom ℝ).map_det (Mi.updateCol l b)
      rw [eq_intCast] at this
      rw [this]
      congr 1
      rw [RingHom.mapMatrix_apply, Matrix.map_updateCol]
      rfl
    rw [h2, h1]
    simp
  have hrel : ∀ i, Mi.det * T i (embed Δ y) = ∑ l, Dv l * T i (embed Δ (u l)) := by
    intro i
    have : ((Mi.det : ℤ) : ℝ) * (T i (embed Δ y) : ℝ)
        = ∑ l, ((Dv l : ℤ):ℝ) * (T i (embed Δ (u l)) : ℝ) := by
      rw [hdetcast, hcol i, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hcr l]; ring
    exact_mod_cast this
  -- the witness
  set z : Point d Δ → ℤ := fun p =>
    (if p = embed Δ y then (P:ℤ) else 0) +
      ∑ l, (if p = embed Δ (u l) then -(q * Dv l) else 0) with hz
  have hyu : ∀ l, embed Δ y ≠ embed Δ (u l) := by
    intro l h
    exact hy (embed_inj hΔ h ▸ huB l)
  have hzy : z (embed Δ y) = (P:ℤ) := by
    simp only [hz, if_true]
    rw [Finset.sum_eq_zero (fun l _ => if_neg (hyu l)), add_zero]
  have hzu : ∀ l, z (embed Δ (u l)) = -(q * Dv l) := by
    intro l
    simp only [hz]
    rw [if_neg (hyu l).symm, zero_add, Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro m _ hm
      exact if_neg (fun h => hm (huinj (embed_inj hΔ h)).symm)
    · simp
  have hzo : ∀ p, p ≠ embed Δ y → (∀ l, p ≠ embed Δ (u l)) → z p = 0 := by
    intro p h1 h2
    simp only [hz]
    rw [if_neg h1, zero_add]
    exact Finset.sum_eq_zero (fun l _ => if_neg (h2 l))
  have hqD : |q| ≤ (P:ℤ) := by
    have h1 : (1:ℤ) ≤ |Mi.det| := Int.one_le_abs hD0
    have h2 : |(P:ℤ)| = |Mi.det| * |q| := by rw [hq, abs_mul]
    rw [Nat.abs_cast] at h2
    rw [h2]
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  have hD1 : 1 ≤ D := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hL _)
  refine ⟨z, hzy, ?_, ?_, ?_⟩
  · intro p
    by_cases h1 : p = embed Δ y
    · rw [h1, hzy, Nat.abs_cast]
      exact_mod_cast Nat.le_mul_of_pos_right P hD1
    · by_cases h2 : ∃ l, p = embed Δ (u l)
      · obtain ⟨l, rfl⟩ := h2
        rw [hzu, abs_neg, abs_mul]
        push_cast
        exact mul_le_mul hqD (hDvle l) (abs_nonneg _) (Int.natCast_nonneg _)
      · rw [hzo p h1 (fun l h => h2 ⟨l, h⟩), abs_zero]
        exact Int.natCast_nonneg _
  · intro p h1 h2
    exact hzo p h2 (fun l => h1 _ (huB l))
  · funext i
    have h1 : ∀ p, T i p * z p = (if p = embed Δ y then T i p * (P:ℤ) else 0) +
        ∑ l, (if p = embed Δ (u l) then T i p * -(q * Dv l) else 0) := by
      intro p
      simp only [hz, mul_add, Finset.mul_sum, mul_ite, mul_zero]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, h1]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : ∑ l, T i (embed Δ (u l)) * -(q * Dv l) = -(q * (Mi.det * T i (embed Δ y))) := by
      rw [hrel i, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [h2, hq]
    ring

end EuclidDiamStream.Dev.A2

namespace EuclidDiamStream

open EuclidDiamStream.Dev.A2

open Classical in
theorem chk_claim_A_2 (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ (n : ℕ) (c : ℝ) (Δ : ℕ), 2 ≤ n → 1 < c → 1 ≤ Δ → d₀ ≤ hardDim n c →
      ∀ lam : ℕ, ∃ (P : ℕ+) (Q : ℕ), 1 ≤ Q ∧
        ∀ U : ℕ+, 2 * Q < (P : ℕ) * (U : ℕ) →
          (99 / 100 : ℝ) ≤ (1 - 2 * (Q : ℝ) / ((P : ℕ) * (U : ℕ) : ℝ)) ^ (n - 1) →
        ∀ (s : ℕ) (T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ) (Dec : (Fin s → ℤ) → Bool),
          IsLinearSketch T lam → hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ →
          (1 - 4 * δ) * 4 ^ hardDim n c ≤
            (((Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))).filter (fun p =>
                (fun i => (T i (embed Δ p.2) : ℝ)) ∉
                  Submodule.span ℝ ((fun (u : Cube (hardDim n c)) (i : Fin s) => (T i (embed Δ u) : ℝ)) ''
                    (↑(hamBall p.1 (hardTau n c)) : Set (Cube (hardDim n c)))))).card : ℝ) := by
  obtain ⟨d₁, h1⟩ := claim_A_1 δ hδ
  refine ⟨max d₁ 1, ?_⟩
  intro n c Δ hn hc hΔ hd₀ lam
  have hd : 0 < hardDim n c := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hd₀)
  set L := max lam 1 with hL
  set D := (n-1).factorial * L ^ (n-1) with hD
  have hD1 : 1 ≤ D := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right lam 1)) _)
  refine ⟨⟨D.factorial, Nat.factorial_pos _⟩, D.factorial * D,
    Nat.mul_pos (Nat.factorial_pos _) hD1, ?_⟩
  intro U hQ h99 s T Dec hsk herr
  have key := h1 n c Δ hn hc hΔ ((le_max_left _ _).trans hd₀) _ U (D.factorial * D)
    (Nat.mul_pos (Nat.factorial_pos _) hD1) hQ h99 s lam T Dec hsk herr
  refine key.trans ?_
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨-, hgood, hτ⟩ := hp
  refine ⟨Finset.mem_univ _, fun hspan => ?_⟩
  have hT : ∀ i q, |T i q| ≤ (L : ℤ) := fun i q =>
    (hsk i q).trans (by exact_mod_cast le_max_left lam 1)
  have hB : (hamBall p.1 (hardTau n c)).card ≤ n - 1 := by
    have := card_hamBall_le n c hd p.1
    omega
  have hy : p.2 ∉ hamBall p.1 (hardTau n c) := by
    simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  obtain ⟨z, z1, z2, z3, z4⟩ := witness (k0 := n-1) (L := L) hΔ (le_max_right _ _) T hT
    (hamBall p.1 (hardTau n c)) hB p.2 hy hspan
  exact hgood z z1 z2 z3 z4

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_claim_A_2 := @EuclidDiamStream.chk_claim_A_2
