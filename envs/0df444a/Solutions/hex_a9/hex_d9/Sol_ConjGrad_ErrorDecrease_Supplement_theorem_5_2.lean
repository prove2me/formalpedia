-- Prove2me | solution 1 for ConjGrad.ErrorDecrease.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:24.9655+00:00
-- url     : https://prove2.me/submissions/33d6b1db-1db7-4ec7-8f9d-2a0a467f75f1

import Mathlib
import Definitions.hex_12.hex_70.Def_ConjGrad_Termination_IsCDRun
import Definitions.hex_eb.hex_c9.Def_ConjGrad_ErrorDecrease_cgIter

open Matrix

open ConjGrad
open ConjGrad.ErrorDecrease

/-- Theorem 5:2 (Hestenes–Stiefel 1952, p. 415), with "essentially" as defined in the paragraph
after it: runs terminating in fewer than `n` steps are disregarded, and the directions are
identified up to nonzero scalar factors. -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (k : Fin n → ℝ) :
    (∀ x₀ : Fin n → ℝ, Termination.IsCDRun A k (fun i => (cgIter A k x₀ i).x)
      (fun i => (cgIter A k x₀ i).r) (fun i => (cgIter A k x₀ i).p)) ∧
    (∀ (x₀ : Fin n → ℝ) (i : ℕ), (cgIter A k x₀ i).p = (cgIter A k x₀ i).r -
      ∑ j ∈ Finset.range i,
        (((cgIter A k x₀ i).r ⬝ᵥ (A *ᵥ (cgIter A k x₀ j).p)) /
          ((cgIter A k x₀ j).p ⬝ᵥ (A *ᵥ (cgIter A k x₀ j).p))) • (cgIter A k x₀ j).p) ∧
    (∀ x r p : ℕ → Fin n → ℝ, Termination.IsCDRun A k x r p →
      (∀ i j, i ≠ j → r i ⬝ᵥ r j = 0) → (∀ i < n, r i ≠ 0) →
      ∃ s : ℕ → ℝ, (∀ i < n, s i ≠ 0 ∧ p i = s i • (cgIter A k (x 0) i).p) ∧
        ∀ i ≤ n, x i = (cgIter A k (x 0) i).x ∧ r i = (cgIter A k (x 0) i).r) := by
          classical
          have hsym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
          have sym (u v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
            simpa only [hsym] using Matrix.dotProduct_transpose_mulVec A u v
          have pos (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ (A *ᵥ u) := by
            simpa using hA.dotProduct_mulVec_pos hu
          have norm_ne (u : Fin n → ℝ) (hu : u ≠ 0) : u ⬝ᵥ u ≠ 0 :=
            mt dotProduct_self_eq_zero.mp hu
          have core (x₀ : Fin n → ℝ) :
              let R := fun i => (cgIter A k x₀ i).r
              let P := fun i => (cgIter A k x₀ i).p
              (∀ i j, j < i → R i ⬝ᵥ P j = 0) ∧
              (∀ i j, j < i → R i ⬝ᵥ R j = 0) ∧
              (∀ i j, j < i → P i ⬝ᵥ (A *ᵥ P j) = 0) ∧
              (∀ i, P i ⬝ᵥ R i = R i ⬝ᵥ R i) ∧
              (∀ i, R i = 0 → P i = 0) := by
            let R := fun i => (cgIter A k x₀ i).r
            let P := fun i => (cgIter A k x₀ i).p
            let a := fun i => (R i ⬝ᵥ R i) / (P i ⬝ᵥ (A *ᵥ P i))
            let b := fun i => (R (i+1) ⬝ᵥ R (i+1)) / (R i ⬝ᵥ R i)
            have rstep (i) : R (i+1) = R i - a i • (A *ᵥ P i) := rfl
            have pstep (i) : P (i+1) = R (i+1) + b i • P i := rfl
            have init : P 0 = R 0 := rfl
            have inv : ∀ i,
                (∀ j < i, R i ⬝ᵥ P j = 0) ∧
                (∀ j < i, R i ⬝ᵥ R j = 0) ∧
                (∀ j < i, P i ⬝ᵥ (A *ᵥ P j) = 0) ∧
                P i ⬝ᵥ R i = R i ⬝ᵥ R i ∧
                (R i = 0 → P i = 0) := by
              intro m
              induction m using Nat.strong_induction_on with
              | h m ih =>
                cases m with
                | zero => simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and, init]; exact id
                | succ i =>
                  obtain ⟨hip, hir, hic, hie, hiz⟩ := ih i (Nat.lt_succ_self i)
                  have pne : P i ≠ 0 → R i ≠ 0 := fun hp hr => hp (hiz hr)
                  have rne : R i ≠ 0 → P i ≠ 0 := by
                    intro hr hp
                    have hz := hie
                    rw [hp, zero_dotProduct] at hz
                    exact norm_ne (R i) hr hz.symm
                  have ha (hr : R i ≠ 0) : a i ≠ 0 :=
                    div_ne_zero (norm_ne _ hr) (ne_of_gt (pos _ (rne hr)))
                  have hnextp : ∀ j < i+1, R (i+1) ⬝ᵥ P j = 0 := by
                    intro j hj
                    rw [rstep, sub_dotProduct, smul_dotProduct, smul_eq_mul]
                    by_cases hji : j = i
                    · subst j
                      rw [dotProduct_comm (R i), hie, dotProduct_comm (A *ᵥ P i)]
                      by_cases hp : P i = 0
                      · have hr : R i = 0 := by
                          apply dotProduct_self_eq_zero.mp
                          simpa [hp] using hie.symm
                        simp [hp, hr]
                      · dsimp [a]
                        field_simp [ne_of_gt (pos _ hp)]
                        <;> ring
                    · have hj' : j < i := by omega
                      rw [hip j hj', dotProduct_comm (A *ᵥ P i), sym, hic j hj']
                      ring
                  have hnextr : ∀ j < i+1, R (i+1) ⬝ᵥ R j = 0 := by
                    intro j hj
                    cases j with
                    | zero => rw [← init]; exact hnextp 0 hj
                    | succ j =>
                      have heq := pstep j
                      have hz := hnextp (j+1) hj
                      rw [heq, dotProduct_add, dotProduct_smul, smul_eq_mul,
                        hnextp j (by omega)] at hz
                      simpa using hz
                  have hnextc : ∀ j < i+1, P (i+1) ⬝ᵥ (A *ᵥ P j) = 0 := by
                    intro j hj
                    rw [pstep, add_dotProduct, smul_dotProduct, smul_eq_mul]
                    by_cases hri : R i = 0
                    · have hp := hiz hri
                      have hrn : R (i+1) = 0 := by simp [rstep, hri, hp]
                      simp [hp, hrn]
                    · by_cases hji : j = i
                      · subst j
                        have ht := congrArg (fun v => R (i+1) ⬝ᵥ v) (rstep i)
                        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hnextr i (by omega)] at ht
                        dsimp [a] at ht
                        dsimp [b]
                        have hd := ne_of_gt (pos _ (rne hri))
                        have hn := norm_ne _ hri
                        field_simp [hd, hn] at ht ⊢
                        nlinarith [ht]
                      · have hj' : j < i := by omega
                        rw [hic j hj', mul_zero, add_zero]
                        by_cases hrj : R j = 0
                        · have hpj := (ih j (by omega)).2.2.2.2 hrj
                          simp [hpj]
                        · have ht := congrArg (fun v => R (i+1) ⬝ᵥ v) (rstep j)
                          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
                            hnextr j (by omega), hnextr (j+1) (by omega)] at ht
                          have hpj : P j ≠ 0 := by
                            intro hpj
                            have hh := (ih j (by omega)).2.2.2.1
                            rw [hpj, zero_dotProduct] at hh
                            exact norm_ne _ hrj hh.symm
                          have haj : a j ≠ 0 := div_ne_zero (norm_ne _ hrj) (ne_of_gt (pos _ hpj))
                          exact (mul_eq_zero.mp (by linarith : a j * (R (i+1) ⬝ᵥ (A *ᵥ P j)) = 0)).resolve_left haj
                  refine ⟨hnextp, hnextr, hnextc, ?_, ?_⟩
                  · rw [pstep, add_dotProduct, smul_dotProduct, smul_eq_mul,
                      dotProduct_comm (P i), hnextp i (by omega)]
                    ring
                  · intro hz
                    simp [pstep, b, hz]
            exact ⟨fun i j hj => (inv i).1 j hj,
              fun i j hj => (inv i).2.1 j hj,
              fun i j hj => (inv i).2.2.1 j hj,
              fun i => (inv i).2.2.2.1,
              fun i => (inv i).2.2.2.2⟩
          have run (x₀ : Fin n → ℝ) : Termination.IsCDRun A k
              (fun i => (cgIter A k x₀ i).x) (fun i => (cgIter A k x₀ i).r)
              (fun i => (cgIter A k x₀ i).p) := by
            refine ⟨?_, ?_, ?_⟩
            · intro i
              induction i with
              | zero => rfl
              | succ i ih =>
                change (cgIter A k x₀ i).r - cgAlpha A (cgIter A k x₀ i) • (A *ᵥ (cgIter A k x₀ i).p) =
                  k - A *ᵥ ((cgIter A k x₀ i).x + cgAlpha A (cgIter A k x₀ i) • (cgIter A k x₀ i).p)
                rw [ih, mulVec_add, mulVec_smul]
                abel
            · intro i
              change (cgIter A k x₀ i).x + cgAlpha A (cgIter A k x₀ i) • (cgIter A k x₀ i).p = _
              rw [cgAlpha, (core x₀).2.2.2.1 i]
            · intro i j hj
              exact (core x₀).2.2.1 (i+1) j (by omega)
          have projection (x₀ : Fin n → ℝ) (i : ℕ) :
              (cgIter A k x₀ i).p = (cgIter A k x₀ i).r -
                ∑ j ∈ Finset.range i,
                  (((cgIter A k x₀ i).r ⬝ᵥ (A *ᵥ (cgIter A k x₀ j).p)) /
                    ((cgIter A k x₀ j).p ⬝ᵥ (A *ᵥ (cgIter A k x₀ j).p))) • (cgIter A k x₀ j).p := by
            let R := fun i => (cgIter A k x₀ i).r
            let P := fun i => (cgIter A k x₀ i).p
            let b := fun i => (R (i+1) ⬝ᵥ R (i+1)) / (R i ⬝ᵥ R i)
            have ps (i) : P (i+1) = R (i+1) + b i • P i := rfl
            have hc := (core x₀).2.2.1
            change P i = R i - ∑ j ∈ Finset.range i, (R i ⬝ᵥ (A *ᵥ P j) / (P j ⬝ᵥ (A *ᵥ P j))) • P j
            cases i with
            | zero => simp [P, R, cgIter]
            | succ i =>
              have hsum : ∑ j ∈ Finset.range i,
                  (R (i+1) ⬝ᵥ (A *ᵥ P j) / (P j ⬝ᵥ (A *ᵥ P j))) • P j = 0 := by
                apply Finset.sum_eq_zero
                intro j hj
                have h1 := hc (i+1) j (by simpa using (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
                change P (i+1) ⬝ᵥ (A *ᵥ P j) = 0 at h1
                rw [ps, add_dotProduct, smul_dotProduct, smul_eq_mul,
                  hc i j (Finset.mem_range.mp hj)] at h1
                simp only [mul_zero, add_zero] at h1
                simp [h1]
              have hlast : (R (i+1) ⬝ᵥ (A *ᵥ P i) / (P i ⬝ᵥ (A *ᵥ P i))) • P i = -b i • P i := by
                by_cases hp : P i = 0
                · simp [hp]
                · have h1 := hc (i+1) i (Nat.lt_succ_self i)
                  change P (i+1) ⬝ᵥ (A *ᵥ P i) = 0 at h1
                  rw [ps, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1
                  have he : R (i+1) ⬝ᵥ (A *ᵥ P i) / (P i ⬝ᵥ (A *ᵥ P i)) = -b i := by
                    apply (div_eq_iff (ne_of_gt (pos _ hp))).mpr
                    linarith
                  rw [he]
              rw [Finset.sum_range_succ, hsum, zero_add, hlast, ps]
              module
          refine ⟨run, projection, ?_⟩
          intro x r p hr ho hn
          have li : LinearIndependent ℝ (fun j : Fin n => r j) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg j
            have hh := congrArg (fun v => v ⬝ᵥ r j) hg
            simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hh
            have he : ∑ i : Fin n, g i * (r i ⬝ᵥ r j) = g j * (r j ⬝ᵥ r j) := by
              apply Finset.sum_eq_single j
              · intro i hi hij
                rw [ho i j (fun he => hij (Fin.ext he)), mul_zero]
              · simp
            rw [he] at hh
            exact (mul_eq_zero.mp hh).resolve_right (norm_ne _ (hn j j.isLt))
          have hspan : Submodule.span ℝ (Set.range (fun j : Fin n => r j)) = ⊤ :=
            li.span_eq_top_of_card_eq_finrank' (by simp)
          have sep (v : Fin n → ℝ) (hv : ∀ j < n, v ⬝ᵥ r j = 0) : v = 0 := by
            have hall (w : Fin n → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range (fun j : Fin n => r j))) :
                v ⬝ᵥ w = 0 := by
              induction hw using Submodule.span_induction with
              | mem w hw =>
                obtain ⟨j, rfl⟩ := hw
                exact hv j j.isLt
              | zero => simp
              | add w z hw hz ihw ihz => simp [dotProduct_add, ihw, ihz]
              | smul a w hw ihw => simp [dotProduct_smul, ihw]
            apply dotProduct_self_eq_zero.mp
            exact hall v (by rw [hspan]; trivial)
          have rn : r n = 0 := sep _ (fun j hj => ho n j (by omega))
          let t := fun i => (p i ⬝ᵥ r i) / (p i ⬝ᵥ (A *ᵥ p i))
          have rs (i) : r (i+1) = r i - t i • (A *ᵥ p i) := by
            rw [hr.residual (i+1), hr.residual i, hr.step i, mulVec_add, mulVec_smul]
            change k - (A *ᵥ x i + t i • (A *ᵥ p i)) = _
            abel
          have tn (i) (hi : i < n) : t i ≠ 0 := by
            intro ht
            have he : r (i+1) = r i := by simp [rs, ht]
            have hh := ho (i+1) i (by omega)
            rw [he] at hh
            exact hn i hi (dotProduct_self_eq_zero.mp hh)
          have cn (i) (hi : i < n) : p i ⬝ᵥ r i ≠ 0 := by
            intro hh
            exact tn i hi (by simp [t, hh])
          have pn (i) (hi : i < n) : p i ≠ 0 := by
            intro hh
            exact cn i hi (by simp [hh])
          have cc (i j : ℕ) (hij : i ≠ j) : p i ⬝ᵥ (A *ᵥ p j) = 0 := by
            rcases lt_or_gt_of_ne hij with hij | hij
            · rw [sym]
              cases j with
              | zero => omega
              | succ j => exact hr.conj j i (by omega)
            · cases i with
              | zero => omega
              | succ i => exact hr.conj i j (by omega)
          have dr (i j : ℕ) (hij : i ≠ j) : p i ⬝ᵥ r (j+1) = p i ⬝ᵥ r j := by
            rw [rs, dotProduct_sub, dotProduct_smul, smul_eq_mul, cc i j hij]
            ring
          have past (i j : ℕ) (hji : j ≤ i) : p i ⬝ᵥ r j = p i ⬝ᵥ r i := by
            have aux : ∀ d, p i ⬝ᵥ r (i-d) = p i ⬝ᵥ r i := by
              intro d
              induction d with
              | zero => simp
              | succ d ih =>
                by_cases hd : d < i
                · have he := dr i (i-(d+1)) (by omega)
                  have hind : i-(d+1)+1 = i-d := by omega
                  rw [hind] at he
                  exact he.symm.trans ih
                · have he : i-(d+1) = i-d := by omega
                  rw [he]; exact ih
            simpa [Nat.sub_sub_self hji] using aux (i-j)
          have future (i j : ℕ) (hi : i < j) (hj : j ≤ n) : p i ⬝ᵥ r j = 0 := by
            have aux : ∀ d, i < n-d → p i ⬝ᵥ r (n-d) = 0 := by
              intro d
              induction d with
              | zero => simp [rn]
              | succ d ih =>
                intro hh
                have he := dr i (n-(d+1)) (by omega)
                have hind : n-(d+1)+1 = n-d := by omega
                rw [hind] at he
                rw [← he]
                exact ih (by omega)
            simpa [Nat.sub_sub_self hj] using aux (n-j) (by omega)
          let s := fun i => (p i ⬝ᵥ r i) / (r i ⬝ᵥ r i)
          let Q := fun i => (s i)⁻¹ • p i
          have sn (i) (hi : i < n) : s i ≠ 0 := div_ne_zero (cn i hi) (norm_ne _ (hn i hi))
          have pq (i) (hi : i < n) : p i = s i • Q i := by
            simp [Q, smul_smul, sn i hi]
          have qdot (i j : ℕ) (hi : i < n) (hj : j < n) :
              Q i ⬝ᵥ r j = if j ≤ i then r i ⬝ᵥ r i else 0 := by
            dsimp [Q]
            rw [smul_dotProduct, smul_eq_mul]
            split_ifs with hji
            · rw [past i j hji]
              dsimp [s]
              field_simp [cn i hi, norm_ne _ (hn i hi)]
            · rw [future i j (by omega) (by omega), mul_zero]
          have q0 (hn0 : 0 < n) : Q 0 = r 0 := by
            apply sub_eq_zero.mp
            apply sep
            intro j hj
            rw [sub_dotProduct, qdot 0 j hn0 hj]
            by_cases hj0 : j = 0
            · subst j; simp
            · rw [if_neg (by omega), ho 0 j (by omega)]
              ring
          have qs (i) (hi : i+1 < n) : Q (i+1) = r (i+1) +
              ((r (i+1) ⬝ᵥ r (i+1)) / (r i ⬝ᵥ r i)) • Q i := by
            apply sub_eq_zero.mp
            apply sep
            intro j hj
            rw [sub_dotProduct, qdot (i+1) j hi hj, add_dotProduct,
              smul_dotProduct, smul_eq_mul, qdot i j (by omega) hj]
            by_cases hji : j ≤ i
            · rw [if_pos (by omega), if_pos hji, ho (i+1) j (by omega)]
              field_simp [norm_ne _ (hn i (by omega))]
              <;> ring
            · by_cases hje : j = i+1
              · subst j
                rw [if_pos (by omega), if_neg (by omega)]
                ring
              · rw [if_neg (by omega), if_neg hji, ho (i+1) j (by omega)]
                ring
          have qn (i) (hi : i < n) : Q i ≠ 0 := by
            intro hz
            exact pn i hi (by rw [pq i hi, hz, smul_zero])
          have ts (i) (hi : i < n) : t i • p i =
              ((r i ⬝ᵥ r i) / (Q i ⬝ᵥ (A *ᵥ Q i))) • Q i := by
            dsimp only [t]
            rw [pq i hi]
            simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul, smul_smul,
              qdot i i hi hi, if_pos le_rfl]
            congr 1
            field_simp [sn i hi, ne_of_gt (pos _ (qn i hi))]
            <;> ring
          have matchrun : ∀ i, i ≤ n →
              (x i = (cgIter A k (x 0) i).x ∧ r i = (cgIter A k (x 0) i).r) ∧
              (i < n → Q i = (cgIter A k (x 0) i).p) := by
            intro i
            induction i with
            | zero =>
              intro hi
              refine ⟨⟨rfl, hr.residual 0⟩, ?_⟩
              intro hh
              exact (q0 hh).trans (hr.residual 0)
            | succ i ih =>
              intro hi
              obtain ⟨⟨hx, hr'⟩, hp⟩ := ih (by omega)
              have hin : i < n := by omega
              have hp' := hp hin
              have ht : t i • p i = cgAlpha A (cgIter A k (x 0) i) • (cgIter A k (x 0) i).p := by
                rw [ts i hin, hr', hp']
                rfl
              have hxnext : x (i+1) = (cgIter A k (x 0) (i+1)).x := by
                rw [hr.step i]
                change x i + t i • p i = _
                rw [hx, ht]
                rfl
              have hrnext : r (i+1) = (cgIter A k (x 0) (i+1)).r := by
                rw [hr.residual (i+1), hxnext]
                exact ((run (x 0)).residual (i+1)).symm
              refine ⟨⟨hxnext, hrnext⟩, ?_⟩
              intro hh
              rw [qs i hh, hrnext, hr', hp']
              rfl
          refine ⟨s, ?_, ?_⟩
          · intro i hi
            exact ⟨sn i hi, (pq i hi).trans (congrArg (fun v => s i • v) ((matchrun i (by omega)).2 hi))⟩
          · intro i hi
            exact (matchrun i hi).1
