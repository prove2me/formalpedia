-- Prove2me | solution 1 for ConjGrad.ErrorDecrease.Supplement.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:43.527905+00:00
-- url     : https://prove2.me/submissions/f6594469-75dc-4b95-8ca6-5cd0f2987f73

import Mathlib
import Definitions.hex_eb.hex_c9.Def_ConjGrad_ErrorDecrease_cgIter
import Definitions.hex_d9.hex_72.Def_ConjGrad_ErrorDecrease_errorFun

open Matrix

open ConjGrad
open ConjGrad.ErrorDecrease

/-- Theorem 6:2 (Hestenes–Stiefel 1952, p. 416): `xᵢ` is the unique point of the convex hull
`Sᵢ` of `x₀, …, xᵢ` with the shortest error vector `h − x`. -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (k x₀ h : Fin n → ℝ) (hh : A *ᵥ h = k) (i : ℕ) :
    (cgIter A k x₀ i).x ∈ convexHull ℝ (Set.range fun j : Fin (i + 1) => (cgIter A k x₀ j).x) ∧
    ∀ y ∈ convexHull ℝ (Set.range fun j : Fin (i + 1) => (cgIter A k x₀ j).x),
      y ≠ (cgIter A k x₀ i).x →
      (h - (cgIter A k x₀ i).x) ⬝ᵥ (h - (cgIter A k x₀ i).x) < (h - y) ⬝ᵥ (h - y) := by
        have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
          intro u v
          have hT : Aᵀ = A := by
            have := hA.1
            rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
        have hpos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (A *ᵥ w) := by
          intro w hw
          simpa using hA.dotProduct_mulVec_pos hw
        have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
          intro w
          by_cases hw : w = 0
          · simp [hw]
          · exact (hpos w hw).le
        have hself : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ w := fun w =>
          Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
        have hzero : ∀ w : Fin n → ℝ, w ⬝ᵥ w = 0 → w = 0 := fun w hw => dotProduct_self_eq_zero.mp hw
        suffices key : ∀ (X R P : ℕ → (Fin n → ℝ)) (α β : ℕ → ℝ),
            R 0 = k - A *ᵥ X 0 → P 0 = R 0 →
            (∀ i, α i = R i ⬝ᵥ R i / (P i ⬝ᵥ (A *ᵥ P i))) →
            (∀ i, β i = R (i+1) ⬝ᵥ R (i+1) / (R i ⬝ᵥ R i)) →
            (∀ i, X (i+1) = X i + α i • P i) →
            (∀ i, R (i+1) = R i - α i • (A *ᵥ P i)) →
            (∀ i, P (i+1) = R (i+1) + β i • P i) →
            ∀ y ∈ convexHull ℝ (Set.range fun j : Fin (i + 1) => X j),
              y ≠ X i → (h - X i) ⬝ᵥ (h - X i) < (h - y) ⬝ᵥ (h - y) by
          refine ⟨subset_convexHull ℝ _ ⟨Fin.last i, by simp⟩, ?_⟩
          exact key (fun i => (cgIter A k x₀ i).x) (fun i => (cgIter A k x₀ i).r)
            (fun i => (cgIter A k x₀ i).p) (fun i => cgAlpha A (cgIter A k x₀ i))
            (fun i => (cgIter A k x₀ (i+1)).r ⬝ᵥ (cgIter A k x₀ (i+1)).r /
              ((cgIter A k x₀ i).r ⬝ᵥ (cgIter A k x₀ i).r))
            rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        intro X R P α β hR0 hP0 hα hβ hX hRs hPs
        have hα0 : ∀ i, 0 ≤ α i := fun i => by rw [hα]; exact div_nonneg (hself _) (hnn _)
        have hβ0 : ∀ i, 0 ≤ β i := fun i => by rw [hβ]; exact div_nonneg (hself _) (hself _)
        have hRX : ∀ i, R i = k - A *ᵥ X i := by
          intro i
          induction i with
          | zero => exact hR0
          | succ i ih =>
            rw [hRs, hX, ih, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
        have hRP0 : ∀ i, R i = 0 → P i = 0 := by
          intro i hi
          cases i with
          | zero => rw [hP0, hi]
          | succ i => rw [hPs, hβ, hi]; simp
        have hαP : ∀ i, α i = 0 → P i = 0 := by
          intro i hi
          rw [hα, div_eq_zero_iff] at hi
          rcases hi with hi | hi
          · exact hRP0 i (hzero _ hi)
          · by_contra hne
            exact (hpos _ hne).ne' hi
        have hQ : ∀ i, (∀ j < i, R i ⬝ᵥ P j = 0 ∧ R i ⬝ᵥ R j = 0 ∧ P i ⬝ᵥ (A *ᵥ P j) = 0) ∧
            R i ⬝ᵥ P i = R i ⬝ᵥ R i := by
          intro i
          induction i with
          | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [hP0]⟩
          | succ i ih =>
            obtain ⟨ih1, ih2⟩ := ih
            have hii : R (i+1) ⬝ᵥ P i = 0 := by
              by_cases hp : P i = 0
              · rw [hp]; simp
              · have hpp := hpos _ hp
                rw [hRs, sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ P i), ih2, hα]
                simp only [smul_eq_mul]
                field_simp
                ring
            have ha : ∀ j < i + 1, R (i+1) ⬝ᵥ P j = 0 := by
              intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
              · rw [hRs, sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ P i), ← hsym,
                  (ih1 j hj).1, (ih1 j hj).2.2]
                simp
              · rw [hj]; exact hii
            have hb : ∀ j < i + 1, R (i+1) ⬝ᵥ R j = 0 := by
              intro j hj
              cases j with
              | zero => rw [← hP0]; exact ha 0 hj
              | succ j =>
                have e : R (j+1) = P (j+1) - β j • P j := by rw [hPs]; abel
                rw [e, dotProduct_sub, dotProduct_smul, ha _ hj, ha j (by omega)]
                simp
            have hRA' : ∀ j < i, R (i+1) ⬝ᵥ (A *ᵥ P j) = 0 := by
              intro j hj
              by_cases h0 : α j = 0
              · rw [hαP j h0]; simp
              · have e : α j • (A *ᵥ P j) = R j - R (j+1) := by rw [hRs]; abel
                have : α j * (R (i+1) ⬝ᵥ (A *ᵥ P j)) = 0 := by
                  rw [← smul_eq_mul, ← dotProduct_smul, e, dotProduct_sub, hb j (by omega),
                    hb (j+1) (by omega)]
                  simp
                rcases mul_eq_zero.mp this with h1 | h1
                · exact absurd h1 h0
                · exact h1
            refine ⟨fun j hj => ⟨ha j hj, hb j hj, ?_⟩, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
              · rw [hPs, add_dotProduct, smul_dotProduct, hRA' j hj, (ih1 j hj).2.2]; simp
              · subst hj
                by_cases h0 : α j = 0
                · rw [hαP j h0]; simp
                · have e : α j • (A *ᵥ P j) = R j - R (j+1) := by rw [hRs]; abel
                  have h1 : α j * (R (j+1) ⬝ᵥ (A *ᵥ P j)) = - (R (j+1) ⬝ᵥ R (j+1)) := by
                    rw [← smul_eq_mul, ← dotProduct_smul, e, dotProduct_sub, hb j (by omega)]
                    simp
                  have hp : P j ≠ 0 := by
                    intro hp; apply h0; rw [hα, hp]; simp
                  have hpp := hpos _ hp
                  have hrr : R j ⬝ᵥ R j ≠ 0 := by
                    intro hr; apply h0; rw [hα, hr]; simp
                  rw [hPs, add_dotProduct, smul_dotProduct, hβ, smul_eq_mul]
                  rw [hα] at h1
                  field_simp at h1 ⊢
                  linear_combination h1
            · rw [hPs, dotProduct_add, dotProduct_smul, hii]; simp
        have hRR : ∀ a b, a ≠ b → R a ⬝ᵥ R b = 0 := by
          intro a b hab
          rcases lt_or_gt_of_ne hab with h1 | h1
          · rw [dotProduct_comm]; exact ((hQ b).1 a h1).2.1
          · exact ((hQ a).1 b h1).2.1
        have hterm : ∃ m ≤ n, R m = 0 := by
          by_contra hcon
          push_neg at hcon
          have hli : LinearIndependent ℝ (fun j : Fin (n+1) => R j) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg l
            have := congrArg (fun v => v ⬝ᵥ R l) hg
            simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at this
            rw [Finset.sum_eq_single l] at this
            · rcases mul_eq_zero.mp this with h1 | h1
              · exact h1
              · exact absurd (hzero _ h1) (hcon l (by omega))
            · intro b _ hb
              rw [hRR b l (fun e => hb (Fin.ext e)), mul_zero]
            · simp
          have := hli.fintype_card_le_finrank
          simp at this
        have hpersist : ∀ m, R m = 0 → ∀ t, R (m + t) = 0 := by
          intro m hm t
          induction t with
          | zero => exact hm
          | succ t ih => rw [← add_assoc, hRs, ih, hRP0 _ ih]; simp
        obtain ⟨m, hmn, hm⟩ := hterm
        have hRN : R (n + i) = 0 := by
          have := hpersist m hm (n + i - m)
          rwa [show m + (n + i - m) = n + i by omega] at this
        have hEN : h - X (n + i) = 0 := by
          have e : A *ᵥ (h - X (n + i)) = 0 := by rw [Matrix.mulVec_sub, hh, ← hRX]; exact hRN
          by_contra hne
          have := hpos _ hne
          rw [e] at this; simp at this
        have hPP : ∀ l d, 0 ≤ P (l + d) ⬝ᵥ P l := by
          intro l d
          induction d with
          | zero => exact hself _
          | succ d ih =>
            rw [← add_assoc, hPs, add_dotProduct, smul_dotProduct, ((hQ (l+d+1)).1 l (by omega)).1,
              smul_eq_mul, zero_add]
            exact mul_nonneg (hβ0 _) ih
        have hEP : ∀ d t, t + d = n + i → ∀ l ≤ t, 0 ≤ (h - X t) ⬝ᵥ P l := by
          intro d
          induction d with
          | zero => intro t ht l _; rw [show t = n + i by omega, hEN]; simp
          | succ d ih =>
            intro t ht l hl
            have e : h - X t = (h - X (t+1)) + α t • P t := by rw [hX]; abel
            rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul]
            have h1 := ih (t+1) (by omega) l (by omega)
            have h2 := hPP l (t - l)
            rw [show l + (t - l) = t by omega] at h2
            have h3 := mul_nonneg (hα0 t) h2
            linarith
        have hXE : ∀ d j, j + d = i → 0 ≤ (h - X i) ⬝ᵥ (X i - X j) := by
          intro d
          induction d with
          | zero => intro j hj; rw [show j = i by omega]; simp
          | succ d ih =>
            intro j hj
            have e : X i - X j = (X i - X (j+1)) + α j • P j := by rw [hX]; abel
            rw [e, dotProduct_add, dotProduct_smul, smul_eq_mul]
            have h1 := ih (j+1) (by omega)
            have h2 := hEP (n + i - i) i (by omega) j (by omega)
            have h3 := mul_nonneg (hα0 j) h2
            linarith
        have hsub : Set.range (fun j : Fin (i + 1) => X j) ⊆
            {y | (h - X i) ⬝ᵥ y ≤ (h - X i) ⬝ᵥ X i} := by
          rintro _ ⟨j, rfl⟩
          have := hXE (i - j) j (by omega)
          simp only [Set.mem_setOf_eq]
          rw [dotProduct_sub] at this
          linarith
        have hconv : Convex ℝ {y | (h - X i) ⬝ᵥ y ≤ (h - X i) ⬝ᵥ X i} :=
          convex_halfSpace_le ⟨fun u v => dotProduct_add _ _ _, fun c u => dotProduct_smul _ _ _⟩ _
        intro y hy hne
        have hy' := convexHull_min hsub hconv hy
        simp only [Set.mem_setOf_eq] at hy'
        have hw : 0 < (X i - y) ⬝ᵥ (X i - y) := by
          rcases (hself (X i - y)).lt_or_eq with h1 | h1
          · exact h1
          · exact absurd (sub_eq_zero.mp (hzero _ h1.symm)).symm hne
        have e : h - y = (h - X i) + (X i - y) := by abel
        rw [e, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (X i - y) (h - X i),
          dotProduct_sub (h - X i) (X i) y]
        linarith
