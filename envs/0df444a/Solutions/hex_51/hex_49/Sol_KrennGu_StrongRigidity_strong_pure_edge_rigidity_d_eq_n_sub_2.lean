-- Prove2me | solution 1 for KrennGu.StrongRigidity.strong_pure_edge_rigidity_d_eq_n_sub_2
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:33:38.093873+00:00
-- url     : https://prove2.me/submissions/a6810040-2755-4dff-9c18-938eb017e937

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Theorems.hex_16.hex_c0.Thm_KrennGu_universal_color_locking

open scoped BigOperators
set_option autoImplicit false

namespace KrennGu

section PmSumPerm

variable {α : Type*} [CommRing α] {N D : ℕ} (W : WeightsN N D α) (ι : Fin N → Fin D)

/-- `pmSumListAux` depends only on `L` when `n = L.length`. -/
lemma pmSumList_nil : pmSumList W ι [] = 1 := rfl

lemma pmSumList_cons_cons (v : Fin N) (vs : List (Fin N)) (h : vs ≠ []) :
    pmSumList W ι (v :: vs) =
      (vs.map (fun u => W (mkEdge v u (ι v) (ι u)) * pmSumList W ι (vs.erase u))).sum := by
  cases vs with
  | nil => exact absurd rfl h
  | cons w ws =>
    dsimp [pmSumList, pmSumListAux]
    congr 1
    apply List.map_congr_left
    intro u hu
    congr 1
    have hlen : (List.erase (w :: ws) u).length = ws.length := by
      rw [List.length_erase_of_mem hu]; simp
    rw [← hlen]

/-- Helper: if `L₁ ~ L₂` are `Nodup` lists, `pmSumList W ι L₁ = pmSumList W ι L₂`. -/
lemma pmSumList_perm : ∀ (n : ℕ) (L₁ L₂ : List (Fin N)),
    L₁.length = n → L₁.Nodup → L₁.Perm L₂ → pmSumList W ι L₁ = pmSumList W ι L₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L₁ L₂ hlen hnd hperm
    have hlen₂ : L₂.length = n := hperm.length_eq.symm.trans hlen
    have hnd₂ : L₂.Nodup := hperm.nodup_iff.mp hnd
    match L₁, L₂ with
    | [], [] => rfl
    | [], _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _, [] => exact absurd hperm.length_eq (by simp)
    | [a], [b] => rfl
    | [a], _ :: _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _ :: _, [b] => exact absurd hperm.length_eq (by simp)
    | a :: b :: L₁', c :: d :: L₂' =>
      -- Use List.Perm.induction_on? Easier: handle two cases: a = c, or a ∈ d :: L₂'!
      by_cases hac : a = c
      · subst hac
        have hperm_tail : (b :: L₁').Perm (d :: L₂') := hperm.cons_inv
        have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
        rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι a (d :: L₂') (List.cons_ne_nil _ _)]
        have hmap_perm : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))).Perm
            ((d :: L₂').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
            apply List.map_congr_left
            intro u hu
            congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]
          exact hperm_tail.map _
        exact hmap_perm.sum_eq
      · -- a ≠ c: first reduce L₂ = c :: d :: L₂' to c :: a :: L₃, and L₁ = a :: b :: L₁' to a :: c :: L₃!
        have ha_in : a ∈ d :: L₂' := by
          have := hperm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with rfl | h
          · exact absurd rfl hac
          · exact h
        have hc_in : c ∈ b :: L₁' := by
          have := hperm.symm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm hac
          · exact h
        let L₃ := (b :: L₁').erase c
        have hperm_1 : (a :: b :: L₁').Perm (a :: c :: L₃) :=
          (List.perm_cons_erase hc_in).cons a
        have hperm_2 : (c :: d :: L₂').Perm (c :: a :: L₃) := by
          have h1 : (a :: c :: L₃).Perm (c :: a :: L₃) := List.Perm.swap c a L₃
          exact (hperm.symm.trans hperm_1).trans h1
        -- Reduce both sides to (a :: c :: L₃) and (c :: a :: L₃) using the same-head case!
        have hsame1 : pmSumList W ι (a :: b :: L₁') = pmSumList W ι (a :: c :: L₃) := by
          have hperm_tail : (b :: L₁').Perm (c :: L₃) := hperm_1.cons_inv
          have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
          rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((c :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        have hsame2 : pmSumList W ι (c :: d :: L₂') = pmSumList W ι (c :: a :: L₃) := by
          have hperm_tail : (d :: L₂').Perm (a :: L₃) := hperm_2.cons_inv
          have hnd_tail : (d :: L₂').Nodup := (List.nodup_cons.mp hnd₂).2
          rw [pmSumList_cons_cons W ι c (d :: L₂') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) =
              ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((a :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((d :: L₂').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen₂ ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        rw [hsame1, hsame2]
        -- Now prove the adjacent swap: pmSumList W ι (a :: c :: L₃) = pmSumList W ι (c :: a :: L₃)!
        have hnd_ac : (a :: c :: L₃).Nodup := hperm_1.nodup_iff.mp hnd
        have ha_not_L₃ : a ∉ L₃ := fun h => (List.nodup_cons.mp hnd_ac).1 (List.mem_cons_of_mem c h)
        have hc_not_L₃ : c ∉ L₃ := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).1
        have hnd_L₃ : L₃.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).2
        have hlen_L₃ : L₃.length + 2 = n := by
          have := hperm_1.length_eq.symm.trans hlen; simpa using this
        rw [pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
        rw [mkEdge_symm a c (ι a) (ι c) hac]
        congr 1
        -- Remaining sums over u ∈ L₃:
        -- LHS: ∑ u ∈ L₃, W(a, u) * pmSumList (c :: L₃.erase u)
        -- RHS: ∑ u ∈ L₃, W(c, u) * pmSumList (a :: L₃.erase u)
        cases hL₃_eq : L₃ with
        | nil => simp
        | cons x xs =>
          -- Expand both sides as double sums over (u, v) ∈ L₃ with u ≠ v!
          have hexp : ∀ (p q : Fin N), p ≠ q → p ∉ L₃ → q ∉ L₃ →
              (L₃.map (fun u => W (mkEdge p u (ι p) (ι u)) * pmSumList W ι ((q :: L₃).erase u))).sum =
              (L₃.map (fun u => (L₃.map (fun v =>
                if v = u then 0 else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum)).sum := by
            intro p q hpq hpL hqL
            congr 1
            apply List.map_congr_left; intro u hu
            have huq : u ≠ q := fun h => hqL (h ▸ hu)
            have her : (q :: L₃).erase u = q :: L₃.erase u := by
              rw [List.erase_cons_tail (by simp [huq.symm])]
            rw [her]
            cases hLu : L₃.erase u with
            | nil =>
              -- L₃ = [u], so pmSumList [q] = 0 and RHS inner sum is 0!
              have hpm0 : pmSumList W ι [q] = 0 := rfl
              rw [hpm0, mul_zero]
              symm; apply List.sum_eq_zero; intro y hy
              rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
              have hvu : v = u := by
                by_contra hne
                have : v ∈ L₃.erase u := (List.mem_erase_of_ne hne).mpr hv
                rw [hLu] at this; exact List.not_mem_nil this
              simp [hvu]
            | cons y ys =>
              rw [pmSumList_cons_cons W ι q (y :: ys) (List.cons_ne_nil _ _), ← hLu]
              -- Turn W(p,u) * ∑_{v ∈ L₃.erase u} W(q,v) * pmSumList ((L₃.erase u).erase v)
              -- into ∑_{v ∈ L₃} if v = u then 0 else ...
              have hmul_sum : ∀ (c0 : α) (M : List α), c0 * M.sum = (M.map (c0 * ·)).sum := by
                intro c0 M; induction M with | nil => simp | cons z zs ihM => simp [mul_add, ihM]
              rw [hmul_sum, List.map_map]
              have hperm_u : L₃.Perm (u :: L₃.erase u) := List.perm_cons_erase hu
              have hsum_eq := (hperm_u.map (fun v =>
                if v = u then (0 : α) else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum_eq
              rw [hsum_eq, List.map_cons, if_pos rfl, List.sum_cons, zero_add]
              congr 1
              apply List.map_congr_left; intro v hv
              have hvu : v ≠ u := fun h => by
                have hnd_u : (u :: L₃.erase u).Nodup := hperm_u.nodup_iff.mp hnd_L₃
                exact (List.nodup_cons.mp hnd_u).1 (h ▸ hv)
              rw [if_neg hvu]; dsimp [Function.comp_apply]; ring
          rw [← hL₃_eq]
          rw [hexp a c hac ha_not_L₃ hc_not_L₃, hexp c a (Ne.symm hac) hc_not_L₃ ha_not_L₃]
          -- Swap double List.sum over L₃!
          have hswap : ∀ (M : List (Fin N)) (f : Fin N → Fin N → α),
              (M.map (fun u => (M.map (fun v => f u v)).sum)).sum =
              (M.map (fun v => (M.map (fun u => f u v)).sum)).sum := by
            intro M f
            have hadd : ∀ (A B : List α), A.length = B.length →
                (List.zipWith (· + ·) A B).sum = A.sum + B.sum := by
              intro A B; induction A generalizing B with
              | nil => intro h; cases B <;> simp_all
              | cons x xs ihA =>
                intro h; cases B with
                | nil => simp at h
                | cons y ys => simp [ihA ys (by simpa using h)]; ring
            have hgen : ∀ (M1 M2 : List (Fin N)),
                (M1.map (fun u => (M2.map (fun v => f u v)).sum)).sum =
                (M2.map (fun v => (M1.map (fun u => f u v)).sum)).sum := by
              intro M1 M2
              induction M1 with
              | nil =>
                simp only [List.map_nil, List.sum_nil]
                symm; apply List.sum_eq_zero; intro x hx
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
              | cons u us ih1 =>
                simp only [List.map_cons, List.sum_cons, ih1]
                have hzip : M2.map (fun v => f u v + (us.map (fun u' => f u' v)).sum) =
                    List.zipWith (· + ·) (M2.map (fun v => f u v))
                      (M2.map (fun v => (us.map (fun u' => f u' v)).sum)) := by
                  induction M2 with | nil => rfl | cons v vs ih2 => simp [ih2]
                rw [hzip, hadd _ _ (by simp)]
            exact hgen M M
          rw [hswap L₃]
          congr 1; apply List.map_congr_left; intro v hv
          congr 1; apply List.map_congr_left; intro u hu
          by_cases hvu : v = u
          · subst hvu; simp
          · rw [if_neg hvu, if_neg (Ne.symm hvu)]
            have hperm_er : ((L₃.erase u).erase v).Perm ((L₃.erase v).erase u) := by
              have h1 : (u :: v :: (L₃.erase u).erase v).Perm L₃ := by
                have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
                exact ((List.perm_cons_erase hv_in).symm.cons u).trans (List.perm_cons_erase hu).symm
              have h2 : (v :: u :: (L₃.erase v).erase u).Perm L₃ := by
                have hu_in : u ∈ L₃.erase v := (List.mem_erase_of_ne (Ne.symm hvu)).mpr hu
                exact ((List.perm_cons_erase hu_in).symm.cons v).trans (List.perm_cons_erase hv).symm
              have h3 : (u :: v :: (L₃.erase u).erase v).Perm (u :: v :: (L₃.erase v).erase u) :=
                (h1.trans h2.symm).trans (List.Perm.swap u v _)
              exact h3.cons_inv.cons_inv
            have hlt : ((L₃.erase u).erase v).length < n := by
              have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
              rw [List.length_erase_of_mem hv_in, List.length_erase_of_mem hu]; omega
            rw [ih _ hlt _ _ rfl ((hnd_L₃.erase u).erase v) hperm_er]
            ring

end PmSumPerm

end KrennGu

namespace KrennGu.StrongRigidity

section Rank1DiagonalPerturbation

variable {F : Type*} [Field F]

/-- **Two-Diagonal Rank-1 Perturbation Lemma (any field `F`)**:
If a `D × D` matrix `M` differs from a rank-1 matrix by a nonzero diagonal spike `α E_{a,a}`,
AND also differs from a rank-1 matrix by a nonzero diagonal spike `β E_{b,b}` with `a ≠ b`,
then `M` is supported exclusively on the `2 × 2` block `{a, b} × {a, b}`. -/
lemma two_diag_rank1_perturbation_support {D : ℕ} (M : Fin D → Fin D → F)
    (a b : Fin D) (hab : a ≠ b)
    (α β : F) (hα : α ≠ 0) (hβ : β ≠ 0)
    (u₁ v₁ u₂ v₂ : Fin D → F)
    (hA : ∀ i j, M i j - (if i = a ∧ j = a then α else 0) = -(u₁ i * v₁ j))
    (hB : ∀ i j, M i j - (if i = b ∧ j = b then β else 0) = -(u₂ i * v₂ j)) :
    ∀ i j : Fin D, ((i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) → M i j = 0 := by
  have hminorA : ∀ r₁ r₂ s₁ s₂ : Fin D,
      (M r₁ s₁ - (if r₁ = a ∧ s₁ = a then α else 0)) * (M r₂ s₂ - (if r₂ = a ∧ s₂ = a then α else 0)) =
      (M r₁ s₂ - (if r₁ = a ∧ s₂ = a then α else 0)) * (M r₂ s₁ - (if r₂ = a ∧ s₁ = a then α else 0)) := by
    intro r₁ r₂ s₁ s₂; rw [hA, hA, hA, hA]; ring
  have hminorB : ∀ r₁ r₂ s₁ s₂ : Fin D,
      (M r₁ s₁ - (if r₁ = b ∧ s₁ = b then β else 0)) * (M r₂ s₂ - (if r₂ = b ∧ s₂ = b then β else 0)) =
      (M r₁ s₂ - (if r₁ = b ∧ s₂ = b then β else 0)) * (M r₂ s₁ - (if r₂ = b ∧ s₁ = b then β else 0)) := by
    intro r₁ r₂ s₁ s₂; rw [hB, hB, hB, hB]; ring
  intro i j hij
  by_cases hia : i = a
  · subst i
    have hj : j ≠ a ∧ j ≠ b := by
      rcases hij with ⟨h, _⟩ | h
      · exact absurd rfl h
      · exact h
    have mA := hminorA a b b j
    have mB := hminorB a b b j
    simp only [hab, hab.symm, hj.1, hj.2, and_self, and_false, false_and, ↓reduceIte, sub_zero] at mA mB
    have hmul : β * M a j = 0 := by
      calc β * M a j = (M a b * M b j - M a j * (M b b - β)) - (M a b * M b j - M a j * M b b) := by ring
        _ = 0 := by rw [← mB, ← mA]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hβ
  · by_cases hib : i = b
    · subst i
      have hj : j ≠ a ∧ j ≠ b := by
        rcases hij with ⟨_, h⟩ | h
        · exact absurd rfl h
        · exact h
      have mA := hminorA b a a j
      have mB := hminorB b a a j
      simp only [hab, hab.symm, hj.1, hj.2, and_self, and_false, false_and, ↓reduceIte, sub_zero] at mA mB
      have hmul : α * M b j = 0 := by
        calc α * M b j = (M b a * M a j - M b j * (M a a - α)) - (M b a * M a j - M b j * M a a) := by ring
          _ = 0 := by rw [← mA, ← mB]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hα
    · by_cases hja : j = a
      · subst j
        have mA := hminorA b i a b
        have mB := hminorB b i a b
        simp only [hab, hab.symm, hia, hib, and_self, and_false, false_and, ↓reduceIte, sub_zero] at mA mB
        have hmul : β * M i a = 0 := by
          calc β * M i a = (M b a * M i b - (M b b - β) * M i a) - (M b a * M i b - M b b * M i a) := by ring
            _ = 0 := by rw [← mB, ← mA]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hβ
      · by_cases hjb : j = b
        · subst j
          have mA := hminorA a i b a
          have mB := hminorB a i b a
          simp only [hab, hab.symm, hia, hib, and_self, and_false, false_and, ↓reduceIte, sub_zero] at mA mB
          have hmul : α * M i b = 0 := by
            calc α * M i b = (M a b * M i a - (M a a - α) * M i b) - (M a b * M i a - M a a * M i b) := by ring
              _ = 0 := by rw [← mA, ← mB]; ring
          exact (mul_eq_zero.mp hmul).resolve_left hα
        · have mA := hminorA a i a j
          have mB := hminorB a i a j
          simp only [hab, hab.symm, hia, hib, hja, hjb, and_self, and_false, false_and, ↓reduceIte, sub_zero] at mA mB
          have hmul : α * M i j = 0 := by
            calc α * M i j = (M a a * M i j - M a j * M i a) - ((M a a - α) * M i j - M a j * M i a) := by ring
              _ = 0 := by rw [mB, mA]; ring
          exact (mul_eq_zero.mp hmul).resolve_left hα

/-- **Three-Diagonal Rank-1 Perturbation Lemma (3-line corollary, any field `F`)**:
If `M` admits 3 distinct nonzero diagonal spikes `α_k E_{c_k, c_k}` (`k = 1, 2, 3`)
such that each `M - α_k E_{c_k, c_k}` has rank ≤ 1, then `M = 0` identically. -/
lemma three_diag_rank1_perturbation_zero {D : ℕ} (M : Fin D → Fin D → F)
    (c₁ c₂ c₃ : Fin D) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (α₁ α₂ α₃ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0)
    (u₁ v₁ u₂ v₂ u₃ v₃ : Fin D → F)
    (h1 : ∀ i j, M i j - (if i = c₁ ∧ j = c₁ then α₁ else 0) = -(u₁ i * v₁ j))
    (h2 : ∀ i j, M i j - (if i = c₂ ∧ j = c₂ then α₂ else 0) = -(u₂ i * v₂ j))
    (h3 : ∀ i j, M i j - (if i = c₃ ∧ j = c₃ then α₃ else 0) = -(u₃ i * v₃ j)) :
    ∀ i j : Fin D, M i j = 0 := by
  intro i j
  by_cases hi1 : i = c₁
  · subst i
    exact two_diag_rank1_perturbation_support M c₂ c₃ h23 α₂ α₃ hα₂ hα₃ u₂ v₂ u₃ v₃ h2 h3 c₁ j
      (Or.inl ⟨h12, h13⟩)
  · by_cases hi2 : i = c₂
    · subst i
      exact two_diag_rank1_perturbation_support M c₁ c₃ h13 α₁ α₃ hα₁ hα₃ u₁ v₁ u₃ v₃ h1 h3 c₂ j
        (Or.inl ⟨h12.symm, h23⟩)
    · exact two_diag_rank1_perturbation_support M c₁ c₂ h12 α₁ α₂ hα₁ hα₂ u₁ v₁ u₂ v₂ h1 h2 i j
        (Or.inl ⟨hi1, hi2⟩)

end Rank1DiagonalPerturbation

end KrennGu.StrongRigidity

open KrennGu KrennGu.StrongRigidity in
theorem solution {F : Type*} [Field F] [Infinite F] {N : ℕ} (hN : 6 ≤ N)
    (W : WeightsN N (N - 2) F) (hW : EqSystemN N (N - 2) W) :
    ∀ u : Fin N, ∃ (v_of : Fin (N - 2) ↪ {v : Fin N // v ≠ u})
      (w : Fin N) (_hw_ne : w ≠ u) (_hw_disj : ∀ c, (v_of c).1 ≠ w)
      (S_act : Finset (Fin (N - 2))),
      S_act.card ≤ 2 ∧
      (∀ c : Fin (N - 2), (∀ j a : Fin (N - 2), a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin (N - 2), W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (∀ c : Fin (N - 2), c ∉ S_act →
        (∀ j a : Fin (N - 2), (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
        W (mkEdge u (v_of c).1 c c) ≠ 0) ∧
      (S_act.card = 2 → ∀ j k : Fin (N - 2), (j ∉ S_act ∨ k ∉ S_act) → W (mkEdge u w j k) = 0) ∧
      (S_act.card = 2 → ∀ c ∈ S_act, ∀ j : Fin (N - 2), j ∉ S_act → W (mkEdge u (v_of c).1 j c) = 0) ∧
      ((∀ j k : Fin (N - 2), W (mkEdge u w j k) = 0) → S_act = ∅) ∧
      (∀ c ∈ S_act, ∃ (P C : F), P ≠ 0 ∧ C ≠ 0 ∧
        ∃ q : Fin (N - 2) → F, ∀ j k : Fin (N - 2),
          W (mkEdge u w j k) * P + W (mkEdge u (v_of c).1 j c) * q k =
            if j = c ∧ k = c then C else 0) := by
  classical
  let D := N - 2
  have hD : 4 ≤ D := by omega
  intro u
  -- Step 1: Apply Theorem A (universal_color_locking) at vertex u!
  obtain ⟨v_of, hv_lock⟩ := universal_color_locking (by omega : 4 ≤ N) (by omega : 3 ≤ D) W hW u
  -- Find the unique unlocked neighbor w ∈ Fin N \ ({u} ∪ range v_of)!
  let lockedSet : Finset (Fin N) := Finset.univ.image (fun c : Fin D => (v_of c).1)
  have hcard_locked : lockedSet.card = D := by
    rw [Finset.card_image_of_injective _ (fun c1 c2 h => v_of.injective (Subtype.ext h)), Finset.card_fin]
  have hu_not_locked : u ∉ lockedSet := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    exact (v_of c).2 hc
  let usedSet : Finset (Fin N) := insert u lockedSet
  have hcard_used : usedSet.card = N - 1 := by
    rw [Finset.card_insert_of_notMem hu_not_locked, hcard_locked]; omega
  have hex_w : ∃ w : Fin N, w ∉ usedSet := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ usedSet := fun x _ => hno x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_fin, hcard_used] at hle; omega
  rcases hex_w with ⟨w, hw_not_used⟩
  have hw_ne : w ≠ u := fun h => hw_not_used (h ▸ Finset.mem_insert_self u lockedSet)
  have hw_disj : ∀ c : Fin D, (v_of c).1 ≠ w := fun c h =>
    hw_not_used (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, h⟩))
  -- Build permutation of List.finRange N as u :: w :: ((List.finRange D).map (fun c => (v_of c).1))
  let L_locked : List (Fin N) := (List.finRange D).map (fun c => (v_of c).1)
  have hL_perm : (List.finRange N).Perm (u :: w :: L_locked) := by
    have hnd1 : (List.finRange N).Nodup := List.nodup_finRange N
    have hnd_L : L_locked.Nodup := (List.nodup_finRange D).map (fun c1 c2 h => v_of.injective (Subtype.ext h))
    have hnd2 : (u :: w :: L_locked).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hnd_L⟩
      · intro h; rcases List.mem_cons.mp h with rfl | hmem
        · exact hw_ne.symm rfl
        · rcases List.mem_map.mp hmem with ⟨c, _, hc⟩; exact (v_of c).2 hc
      · intro hmem; rcases List.mem_map.mp hmem with ⟨c, _, hc⟩; exact hw_disj c hc
    have hlen : (u :: w :: L_locked).length = N := by simp [L_locked]; omega
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_finRange, true_iff]
    by_contra hx
    have hsub : (u :: w :: L_locked).toFinset ⊆ Finset.univ.erase x := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨fun hyx => hx (hyx ▸ List.mem_toFinset.mp hy), Finset.mem_univ y⟩
    have hcard_l : (u :: w :: L_locked).toFinset.card = N := by
      rw [List.toFinset_card_of_nodup hnd2, hlen]
    have hle := Finset.card_le_card hsub
    rw [hcard_l, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hle
    omega
  -- Helper: build vertex coloring from (cu, cw, f : Fin D → Fin D)
  let mkCol (cu cw : Fin D) (f : Fin D → Fin D) : Fin N → Fin D := fun x =>
    if x = u then cu
    else if x = w then cw
    else if h : ∃ c : Fin D, (v_of c).1 = x then f (Classical.choose h)
    else cu
  have hmk_u : ∀ cu cw f, mkCol cu cw f u = cu := fun cu cw f => by simp [mkCol]
  have hmk_w : ∀ cu cw f, mkCol cu cw f w = cw := fun cu cw f => by simp [mkCol, hw_ne]
  have hmk_v : ∀ cu cw f c, mkCol cu cw f (v_of c).1 = f c := by
    intro cu cw f c
    dsimp [mkCol]
    rw [if_neg (v_of c).2, if_neg (hw_disj c)]
    have hex : ∃ c' : Fin D, (v_of c').1 = (v_of c).1 := ⟨c, rfl⟩
    rw [dif_pos hex]
    congr 1
    exact v_of.injective (Subtype.ext (Classical.choose_spec hex))
  -- pmSumList depends only on coloring restricted to L
  have hpm_congr : ∀ (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
      (∀ x ∈ L, ι₁ x = ι₂ x) → pmSumList W ι₁ L = pmSumList W ι₂ L := by
    intro L
    have haux : ∀ (k : ℕ) (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
        L.length = k → (∀ x ∈ L, ι₁ x = ι₂ x) → pmSumListAux W ι₁ k L = pmSumListAux W ι₂ k L := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro L ι₁ ι₂ hlen hcong
        match k, L with
        | 0, _ => rfl
        | 1, _ => rfl
        | _ + 2, [] => rfl
        | _ + 2, [_] => rfl
        | k' + 2, v :: vs =>
          cases vs with
          | nil => rfl
          | cons y ys =>
            simp only [pmSumListAux]
            congr 1; apply List.map_congr_left; intro z hz
            rw [hcong v List.mem_cons_self, hcong z (List.mem_cons_of_mem v hz)]
            congr 1
            exact ihk k' (by omega) ((y :: ys).erase z) ι₁ ι₂
              (by rw [List.length_erase_of_mem hz]; simp only [List.length_cons] at hlen ⊢; omega)
              (fun q hq => hcong q (List.mem_cons_of_mem v (List.mem_of_mem_erase hq)))
    exact fun ι₁ ι₂ h => haux L.length L ι₁ ι₂ rfl h
  -- Key Step 2 identity: for ANY c : Fin D, ANY f : Fin D → Fin D with f c = c and ∀ s ≠ c, f s ≠ s,
  -- and ANY j k : Fin D:
  --   W (mkEdge u w j k) * pmSumList W (mkCol j k f) L_locked +
  --   W (mkEdge u (v_of c).1 j c) * pmSumList W (mkCol j k f) ((w :: L_locked).erase (v_of c).1) =
  --   if (j = c ∧ k = c ∧ ∀ s, f s = c) then 1 else 0!
  have hkey_eq : ∀ (c : Fin D) (f : Fin D → Fin D),
      f c = c → (∀ s : Fin D, s ≠ c → f s ≠ s) →
      ∀ j k : Fin D,
        W (mkEdge u w j k) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f) L_locked +
        W (mkEdge u (v_of c).1 j c) * pmSumList W (mkCol ⟨0, by omega⟩ k f) ((w :: L_locked).erase (v_of c).1) =
        if j = c ∧ k = c ∧ ∀ s : Fin D, f s = c then 1 else 0 := by
    intro c f hfc hfne j k
    have hpmN := hW (mkCol j k f)
    -- Step A: RHS equals if j = c ∧ k = c ∧ ∀ s, f s = c then 1 else 0
    have hall_iff : allEqual (mkCol j k f) ↔ (j = c ∧ k = c ∧ ∀ s : Fin D, f s = c) := by
      constructor
      · intro hall
        have hjc : j = c := by
          have := hall u (v_of c).1; rwa [hmk_u, hmk_v, hfc] at this
        have hkc : k = c := by
          have := hall w (v_of c).1; rwa [hmk_w, hmk_v, hfc] at this
        refine ⟨hjc, hkc, fun s => ?_⟩
        have := hall (v_of s).1 (v_of c).1; rwa [hmk_v, hmk_v, hfc] at this
      · rintro ⟨hjc, hkc, hfs⟩ x y
        have hval : ∀ z : Fin N, mkCol j k f z = c := by
          intro z
          have hz_mem : z ∈ u :: w :: L_locked := hL_perm.subset (List.mem_finRange z)
          rcases List.mem_cons.mp hz_mem with rfl | hz1
          · rw [hmk_u, hjc]
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · rw [hmk_w, hkc]
            · rcases List.mem_map.mp hz2 with ⟨s, _, rfl⟩
              rw [hmk_v, hfs s]
        rw [hval x, hval y]
    rw [← if_congr hall_iff rfl rfl, ← hpmN]
    -- Step B: expand pmSumN W (mkCol j k f) along u :: w :: L_locked
    dsimp [pmSumN]
    rw [pmSumList_perm W (mkCol j k f) N (List.finRange N) (u :: w :: L_locked)
          List.length_finRange (List.nodup_finRange N) hL_perm]
    rw [pmSumList_cons_cons W (mkCol j k f) u (w :: L_locked) (List.cons_ne_nil _ _)]
    simp only [List.map_cons, List.sum_cons, List.erase_cons_head, hmk_u, hmk_w]
    -- Replace pmSumList on L_locked with mkCol 0 0 f
    have hL_congr : pmSumList W (mkCol j k f) L_locked =
        pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f) L_locked := by
      apply hpm_congr; intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      rw [hmk_v, hmk_v]
    rw [hL_congr]
    congr 1
    -- In the sum over L_locked, ONLY s = c is nonzero (since for s ≠ c, f s ≠ s so W(u, v_of s, j, f s) = 0)!
    dsimp [L_locked]
    rw [List.map_map, (Fin.sum_univ_def _).symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [Function.comp_apply]
    have hrest0 : ∑ s ∈ Finset.univ.erase c,
        W (mkEdge u (v_of s).1 j (mkCol j k f (v_of s).1)) *
          pmSumList W (mkCol j k f) ((w :: List.map (fun c => (v_of c).1) (List.finRange D)).erase (v_of s).1) = 0 := by
      apply Finset.sum_eq_zero; intro s hs
      have hsc : s ≠ c := Finset.ne_of_mem_erase hs
      rw [hmk_v, (hv_lock s).1 j (f s) (hfne s hsc), zero_mul]
    rw [hrest0, add_zero, hmk_v, hfc]
    congr 1
    apply hpm_congr; intro x hx
    have hx_in : x ∈ w :: L_locked := List.mem_of_mem_erase hx
    rcases List.mem_cons.mp hx_in with rfl | hx2
    · rw [hmk_w, hmk_w]
    · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩
      rw [hmk_v, hmk_v]
  -- Define S_act := {c : Fin D | (∃ j k, W (mkEdge u w j k) ≠ 0) ∧
  --   ∃ f : Fin D → Fin D, f c = c ∧ (∀ s ≠ c, f s ≠ s) ∧ pmSumList W (mkCol 0 0 f) L_locked ≠ 0}!
  let hasW : Prop := ∃ j k : Fin D, W (mkEdge u w j k) ≠ 0
  let P_nz (c : Fin D) : Prop :=
    ∃ f : Fin D → Fin D, f c = c ∧ (∀ s : Fin D, s ≠ c → f s ≠ s) ∧
      pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f) L_locked ≠ 0
  let S_act : Finset (Fin D) := Finset.univ.filter (fun c => hasW ∧ P_nz c)
  -- Helper: if c ∈ S_act, then W (mkEdge u w) differs from a rank-1 matrix by a nonzero spike at (c, c)!
  have hcoeff_of_mem : ∀ c ∈ S_act,
      ∃ (P C : F), P ≠ 0 ∧ C ≠ 0 ∧ ∃ q : Fin D → F,
        ∀ j k : Fin D, W (mkEdge u w j k) * P +
          W (mkEdge u (v_of c).1 j c) * q k =
            if j = c ∧ k = c then C else 0 := by
    intro c hc
    have hP : P_nz c := (Finset.mem_filter.mp hc).2.2
    -- Even better: we want the spike α ≠ 0, which comes from evaluating at f_const = fun _ => c
    -- OR using a moment-curve linear combination over all f with f c = c and ∀ s ≠ c, f s ≠ s!
    -- Check: if pmSumList (fun _ => c) L_locked ≠ 0, we can just use f = fun _ => c directly!
    -- What if pmSumList (fun _ => c) L_locked = 0, while some OTHER f has pmSumList f L_locked ≠ 0?
    -- Then taking f_const + t * f (via contracting against lam_s ∈ e_s^⊥!) gives BOTH:
    --   - nonzero coefficient of E_{c, c}: ∏_{s ≠ c} lam_{s, c} ≠ 0, AND
    --   - nonzero P(lam) = ∑_f pmSumList(f) ∏_{s ≠ c} lam_{s, f s} ≠ 0!
    -- Let's construct lam_s ∈ e_s^⊥ with lam_{s, c} ≠ 0 AND P(lam) ≠ 0 directly!
    -- Wait: P(lam) is a multilinear polynomial in (lam_{s, a})_{s ≠ c, a ≠ s} with a nonzero coefficient at f0!
    -- So we can find lam : Fin D → Fin D → F with (∀ s ≠ c, lam s s = 0 ∧ lam s c ≠ 0) and
    -- ∑_{f : f c = c ∧ ∀ s ≠ c, f s ≠ s} pmSumList(f) * ∏_{s ≠ c} lam s (f s) ≠ 0!
    -- Let's prove this in 20 lines by induction on Finset of vertices s ≠ c!
    have hex_lam : ∃ lam : Fin D → Fin D → F,
        (∀ s : Fin D, s ≠ c → lam s s = 0 ∧ lam s c ≠ 0) ∧
        (∑ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
          pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked *
            ∏ s ∈ Finset.univ.erase c, lam s (f.1 s)) ≠ 0 := by
      rcases hP with ⟨f0, hf0_c, hf0_ne, hf0_nz⟩
      -- Substitute lam s a = if a = s then 0 else if a = c then 1 else t ^ ... (even simpler:
      -- lam_t s a := if a = s then 0 else if a = f0 s then (if a = c then 1 else t) else (if a = c then 1 else 0)!)
      -- WAIT A SECOND! Look how genius that 1-variable substitution is:
      -- For each s ≠ c:
      --   if f0 s = c: set lam_t s = e_c (constant, lam_t s c = 1 ≠ 0, lam_t s s = 0)!
      --   if f0 s ≠ c: set lam_t s = e_c + t * e_{f0 s} (lam_t s c = 1 ≠ 0, lam_t s s = 0, lam_t s (f0 s) = t)!
      -- Then as a polynomial in t : Polynomial F:
      --   - For f = f0: ∏_{s ≠ c} lam_t s (f0 s) = t ^ K where K = #{s ≠ c : f0 s ≠ c}!
      --   - For any OTHER f ≠ f0: either some s has f s ∉ {c, f0 s} (product is 0!),
      --     OR every s has f s ∈ {c, f0 s}, and since f ≠ f0, strictly FEWER than K indices s have f s = f0 s ≠ c,
      --     so the degree in t is STRICTLY LESS THAN K!!
      -- Therefore the coefficient of t^K in the polynomial is EXACTLY pmSumList(f0) ≠ 0!!
      let K_set : Finset (Fin D) := (Finset.univ.erase c).filter (fun s => f0 s ≠ c)
      let poly_lam (s : Fin D) (a : Fin D) : Polynomial F :=
        if a = s then 0
        else if a = c then 1
        else if a = f0 s then Polynomial.X
        else 0
      let Q : Polynomial F :=
        ∑ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
          Polynomial.C (pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked) *
            ∏ s ∈ Finset.univ.erase c, poly_lam s (f.1 s)
      have hQ_nz : Q ≠ 0 := by
        intro hQ0
        have hcoeff := congrArg (fun p : Polynomial F => p.coeff K_set.card) hQ0
        rw [Polynomial.coeff_zero] at hcoeff
        dsimp [Q] at hcoeff
        rw [Polynomial.finsetSum_coeff] at hcoeff
        let f0_sub : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s} := ⟨f0, hf0_c, hf0_ne⟩
        have hterm : ∀ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
            (Polynomial.C (pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked) *
              ∏ s ∈ Finset.univ.erase c, poly_lam s (f.1 s)).coeff K_set.card =
            if f = f0_sub then pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f0) L_locked else 0 := by
          intro f
          rw [Polynomial.coeff_C_mul]
          by_cases hff : f = f0_sub
          · subst hff
            rw [if_pos rfl]
            have hprod : ∏ s ∈ Finset.univ.erase c, poly_lam s (f0 s) = Polynomial.X ^ K_set.card := by
              have h1 : ∀ s ∈ Finset.univ.erase c,
                  poly_lam s (f0 s) = if s ∈ K_set then Polynomial.X else 1 := by
                intro s hs
                have hsc : s ≠ c := Finset.ne_of_mem_erase hs
                dsimp [poly_lam, K_set]
                rw [if_neg (hf0_ne s hsc)]
                by_cases hfc0 : f0 s = c
                · simp [hfc0]
                · simp [hfc0, hs]
              rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
              congr 1
              have hsub : (Finset.univ.erase c).filter (fun s => s ∈ K_set) = K_set := by
                ext s; simp [K_set]
              rw [hsub]
            rw [hprod, Polynomial.coeff_X_pow_self, mul_one]
          · rw [if_neg hff]
            -- Either some s ∈ univ.erase c has poly_lam s (f.1 s) = 0, OR the product is X^m with m < K_set.card!
            by_cases hall_in : ∀ s ∈ Finset.univ.erase c, f.1 s = c ∨ f.1 s = f0 s
            · let M_set : Finset (Fin D) := (Finset.univ.erase c).filter (fun s => f.1 s ≠ c)
              have hM_sub : M_set ⊆ K_set := by
                intro s hs
                rcases Finset.mem_filter.mp hs with ⟨hs1, hfc1⟩
                have hfeq : f.1 s = f0 s := (hall_in s hs1).resolve_left hfc1
                exact Finset.mem_filter.mpr ⟨hs1, hfeq ▸ hfc1⟩
              have hM_ssub : M_set ⊂ K_set := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨hM_sub, fun heq => hff (Subtype.ext (funext fun s => ?_))⟩
                change f.1 s = f0 s
                by_cases hsc : s = c
                · rw [hsc, f.2.1, hf0_c]
                · have hs1 : s ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hsc, Finset.mem_univ s⟩
                  by_cases hfc1 : f.1 s = c
                  · have hs_notM : s ∉ M_set := fun h => (Finset.mem_filter.mp h).2 hfc1
                    rw [heq] at hs_notM
                    have hfc0 : f0 s = c := by
                      by_contra hne; exact hs_notM (Finset.mem_filter.mpr ⟨hs1, hne⟩)
                    rw [hfc1, hfc0]
                  · exact (hall_in s hs1).resolve_left hfc1
              have hprod : ∏ s ∈ Finset.univ.erase c, poly_lam s (f.1 s) = Polynomial.X ^ M_set.card := by
                have h1 : ∀ s ∈ Finset.univ.erase c,
                    poly_lam s (f.1 s) = if s ∈ M_set then Polynomial.X else 1 := by
                  intro s hs
                  have hsc : s ≠ c := Finset.ne_of_mem_erase hs
                  dsimp [poly_lam, M_set]
                  rw [if_neg (f.2.2 s hsc)]
                  by_cases hfc1 : f.1 s = c
                  · simp [hfc1]
                  · have hfeq : f.1 s = f0 s := (hall_in s hs).resolve_left hfc1
                    simp [hfc1, hfeq, hs]
                rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
                congr 1
                have hsub : (Finset.univ.erase c).filter (fun s => s ∈ M_set) = M_set := by
                  ext s; simp [M_set]
                rw [hsub]
              have hlt : M_set.card < K_set.card := Finset.card_lt_card hM_ssub
              rw [hprod, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hlt), mul_zero]
            · push Not at hall_in
              rcases hall_in with ⟨s, hs, hne1, hne2⟩
              have h0 : poly_lam s (f.1 s) = 0 := by
                dsimp [poly_lam]; rw [if_neg (f.2.2 s (Finset.ne_of_mem_erase hs)), if_neg hne1, if_neg hne2]
              rw [Finset.prod_eq_zero hs h0, Polynomial.coeff_zero, mul_zero]
        simp_rw [hterm] at hcoeff
        rw [Finset.sum_ite_eq' Finset.univ f0_sub, if_pos (Finset.mem_univ f0_sub)] at hcoeff
        exact hf0_nz hcoeff
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
      have hQt : Q.eval t ≠ 0 := by
        intro h0; apply ht; rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_nz]; exact h0
      refine ⟨fun s a => (poly_lam s a).eval t, ?_, ?_⟩
      · intro s hsc
        dsimp [poly_lam]
        simp [hsc.symm]
      · simpa [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] using hQt
    rcases hex_lam with ⟨lam, hlam_prop, hP_val_nz⟩
    let P_val : F := ∑ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
      pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked *
        ∏ s ∈ Finset.univ.erase c, lam s (f.1 s)
    let C_val : F := ∏ s ∈ Finset.univ.erase c, lam s c
    have hC_nz : C_val ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s hs => (hlam_prop s (Finset.ne_of_mem_erase hs)).2)
    -- Sum hkey_eq over all f : {f // f c = c ∧ ∀ s ≠ c, f s ≠ s} weighted by ∏_{s ≠ c} lam s (f s)!
    let q_vec : Fin D → F := fun k =>
      ∑ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
        pmSumList W (mkCol ⟨0, by omega⟩ k f.1) ((w :: L_locked).erase (v_of c).1) *
          ∏ s ∈ Finset.univ.erase c, lam s (f.1 s)
    have hmat_eq : ∀ j k : Fin D,
        W (mkEdge u w j k) * P_val + W (mkEdge u (v_of c).1 j c) * q_vec k =
        if j = c ∧ k = c then C_val else 0 := by
      intro j k
      have hlhs : W (mkEdge u w j k) * P_val + W (mkEdge u (v_of c).1 j c) * q_vec k =
          ∑ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
            (W (mkEdge u w j k) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked +
             W (mkEdge u (v_of c).1 j c) * pmSumList W (mkCol ⟨0, by omega⟩ k f.1) ((w :: L_locked).erase (v_of c).1)) *
              ∏ s ∈ Finset.univ.erase c, lam s (f.1 s) := by
        dsimp [P_val, q_vec]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro f _; ring
      rw [hlhs]
      let f_const : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s} := ⟨fun _ => c, rfl, fun _ h => h.symm⟩
      have hterm : ∀ f : {f : Fin D → Fin D // f c = c ∧ ∀ s ≠ c, f s ≠ s},
          (W (mkEdge u w j k) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ f.1) L_locked +
           W (mkEdge u (v_of c).1 j c) * pmSumList W (mkCol ⟨0, by omega⟩ k f.1) ((w :: L_locked).erase (v_of c).1)) *
            ∏ s ∈ Finset.univ.erase c, lam s (f.1 s) =
          if f = f_const then (if j = c ∧ k = c then C_val else 0) else 0 := by
        intro f
        rw [hkey_eq c f.1 f.2.1 f.2.2 j k]
        by_cases hff : f = f_const
        · subst hff
          have hallc : ∀ s : Fin D, f_const.1 s = c := fun _ => rfl
          by_cases hjk : j = c ∧ k = c
          · simp [hjk, hallc, C_val, f_const]
          · simp [hjk, f_const]
        · have hnotc : ¬ ∀ s : Fin D, f.1 s = c := fun h => hff (Subtype.ext (funext h))
          simp [hff, hnotc]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ f_const, if_pos (Finset.mem_univ f_const)]
    exact ⟨P_val, C_val, hP_val_nz, hC_nz, q_vec, hmat_eq⟩
  have hrank1_of_mem : ∀ c ∈ S_act,
      ∃ (α : F) (_hα : α ≠ 0) (u_vec v_vec : Fin D → F),
        ∀ j k : Fin D, W (mkEdge u w j k) -
          (if j = c ∧ k = c then α else 0) = -(u_vec j * v_vec k) := by
    intro c hc
    obtain ⟨P_val, C_val, hP_val_nz, hC_nz, q_vec, hmat_eq⟩ := hcoeff_of_mem c hc
    refine ⟨C_val / P_val, div_ne_zero hC_nz hP_val_nz,
      fun j => W (mkEdge u (v_of c).1 j c) / P_val, q_vec, ?_⟩
    intro j k
    have h1 := hmat_eq j k
    by_cases hjk : j = c ∧ k = c
    · rw [if_pos hjk] at h1 ⊢
      apply mul_right_cancel₀ hP_val_nz
      calc (W (mkEdge u w j k) - C_val / P_val) * P_val
          = W (mkEdge u w j k) * P_val - C_val := by rw [sub_mul, div_mul_cancel₀ _ hP_val_nz]
        _ = -(W (mkEdge u (v_of c).1 j c) * q_vec k) := by rw [← h1]; ring
        _ = -(W (mkEdge u (v_of c).1 j c) / P_val * q_vec k) * P_val := by
            rw [neg_mul, mul_assoc, mul_comm (q_vec k) P_val, ← mul_assoc, div_mul_cancel₀ _ hP_val_nz]
    · rw [if_neg hjk] at h1 ⊢
      apply mul_right_cancel₀ hP_val_nz
      calc (W (mkEdge u w j k) - 0) * P_val
          = W (mkEdge u w j k) * P_val := by ring
        _ = -(W (mkEdge u (v_of c).1 j c) * q_vec k) := by rw [← sub_eq_zero, sub_neg_eq_add]; exact h1
        _ = -(W (mkEdge u (v_of c).1 j c) / P_val * q_vec k) * P_val := by
            rw [neg_mul, mul_assoc, mul_comm (q_vec k) P_val, ← mul_assoc, div_mul_cancel₀ _ hP_val_nz]
  -- Now prove S_act.card ≤ 2!
  have hcard_S : S_act.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ S_act.card := by omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hc1 : c₁ ∈ S_act := ht_sub (by simp)
    have hc2 : c₂ ∈ S_act := ht_sub (by simp)
    have hc3 : c₃ ∈ S_act := ht_sub (by simp)
    obtain ⟨α₁, hα₁, u₁, v₁, h1⟩ := hrank1_of_mem c₁ hc1
    obtain ⟨α₂, hα₂, u₂, v₂, h2⟩ := hrank1_of_mem c₂ hc2
    obtain ⟨α₃, hα₃, u₃, v₃, h3⟩ := hrank1_of_mem c₃ hc3
    have hall0 := three_diag_rank1_perturbation_zero (fun j k => W (mkEdge u w j k))
      c₁ c₂ c₃ h12 h13 h23 α₁ α₂ α₃ hα₁ hα₂ hα₃ u₁ v₁ u₂ v₂ u₃ v₃ h1 h2 h3
    have hhasW : hasW := (Finset.mem_filter.mp hc1).2.1
    rcases hhasW with ⟨j, k, hjk⟩
    exact hjk (hall0 j k)
  -- Assemble all 6 conclusions!
  refine ⟨v_of, w, hw_ne, hw_disj, S_act, hcard_S, hv_lock, ?_, ?_, ?_, ?_, hcoeff_of_mem⟩
  · -- (1) For every c ∉ S_act, edge (u, v_of c) is PURE of color c!
    intro c hc_not
    have hnot_both : ¬ (hasW ∧ P_nz c) := fun h => hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
    -- Evaluate hkey_eq at f = fun _ => c and j, k = c:
    have hprod0 : ∀ j k : Fin D, W (mkEdge u w j k) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => c)) L_locked = 0 := by
      intro j k
      by_cases hw0 : hasW
      · have hnotP : ¬ P_nz c := fun hP => hnot_both ⟨hw0, hP⟩
        have hpm0 : pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => c)) L_locked = 0 := by
          by_contra hnz
          exact hnotP ⟨fun _ => c, rfl, fun _ h => h.symm, hnz⟩
        rw [hpm0, mul_zero]
      · have hW0 : W (mkEdge u w j k) = 0 := by
          by_contra hnz; exact hw0 ⟨j, k, hnz⟩
        rw [hW0, zero_mul]
    have hcc := hkey_eq c (fun _ => c) rfl (fun _ h => h.symm) c c
    rw [hprod0 c c, zero_add] at hcc
    have hcc_eq : W (mkEdge u (v_of c).1 c c) *
        pmSumList W (mkCol ⟨0, by omega⟩ c (fun _ => c)) ((w :: L_locked).erase (v_of c).1) = 1 := by
      simpa using hcc
    have hWcc_nz : W (mkEdge u (v_of c).1 c c) ≠ 0 := left_ne_zero_of_mul (by rw [hcc_eq]; exact one_ne_zero)
    have hpm_nz : pmSumList W (mkCol ⟨0, by omega⟩ c (fun _ => c)) ((w :: L_locked).erase (v_of c).1) ≠ 0 :=
      right_ne_zero_of_mul (by rw [hcc_eq]; exact one_ne_zero)
    refine ⟨?_, hWcc_nz⟩
    intro j a hja
    by_cases hac : a = c
    · subst hac
      have hjc : j ≠ a := hja.resolve_right (fun h => h rfl)
      have hj := hkey_eq a (fun _ => a) rfl (fun _ h => h.symm) j a
      rw [hprod0 j a, zero_add, if_neg (by intro h; exact hjc h.1)] at hj
      exact (mul_eq_zero.mp hj).resolve_right hpm_nz
    · exact (hv_lock c).1 j a hac
  · -- (2) If S_act.card = 2, W (mkEdge u w j k) = 0 whenever j ∉ S_act ∨ k ∉ S_act!
    intro hcard2 j k hjk
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard2
    have ha : a ∈ S_act := by rw [hSab]; simp
    have hb : b ∈ S_act := by rw [hSab]; simp
    obtain ⟨α, hα, u₁, v₁, h1⟩ := hrank1_of_mem a ha
    obtain ⟨β, hβ, u₂, v₂, h2⟩ := hrank1_of_mem b hb
    rw [hSab] at hjk
    have hjk' : (j ≠ a ∧ j ≠ b) ∨ (k ≠ a ∧ k ≠ b) := by simpa using hjk
    exact two_diag_rank1_perturbation_support (fun x y => W (mkEdge u w x y)) a b hab α β hα hβ u₁ v₁ u₂ v₂ h1 h2 j k hjk'
  · -- (3) If S_act.card = 2, active locked edges (u, v_of c) (c ∈ S_act) also have W (mkEdge u (v_of c) j c) = 0 for j ∉ S_act!
    intro hcard2 c hc j hj
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard2
    have ha : a ∈ S_act := by rw [hSab]; simp
    have hb : b ∈ S_act := by rw [hSab]; simp
    obtain ⟨α, hα, u₁, v₁, h1⟩ := hrank1_of_mem a ha
    obtain ⟨β, hβ, u₂, v₂, h2⟩ := hrank1_of_mem b hb
    have hW0 : ∀ k : Fin D, W (mkEdge u w j k) = 0 := fun k =>
      two_diag_rank1_perturbation_support (fun x y => W (mkEdge u w x y)) a b hab α β hα hβ u₁ v₁ u₂ v₂ h1 h2 j k
        (Or.inl (by rw [hSab] at hj; simpa using hj))
    -- Pick the other element c' ∈ S_act with c' ≠ c
    obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ S_act, c' ≠ c := by
      rw [hSab] at hc
      rcases Finset.mem_insert.mp hc with rfl | hcb
      · exact ⟨b, hb, hab.symm⟩
      · rw [Finset.mem_singleton.mp hcb]; exact ⟨a, ha, hab⟩
    -- Note: from hrank1_of_mem c hc, we need u_vec j = W(u, v_of c, j, c) / P_val!
    -- Even simpler: use hkey_eq directly! If ∀ k, q_vec k = 0, then W(u, w) = α E_{c,c},
    -- contradicting hrank1_of_mem c' hc'!
    -- Let's extract directly via hrank1_of_mem? No, hrank1_of_mem abstracted u_vec!
    -- So we just check: if W(u, v_of c, j, c) ≠ 0, then for every k, W(u, w, j, k) = 0 implies
    -- for every f with f c = c and ∀ s ≠ c, f s ≠ s:
    --   W(u, v_of c, j, c) * pmSumList(mkCol 0 k f, (w::L).erase (v_of c)) = 0!
    by_contra hWjc_nz
    have hpm_v0 : ∀ (f : Fin D → Fin D), f c = c → (∀ s ≠ c, f s ≠ s) → ∀ k : Fin D,
        pmSumList W (mkCol ⟨0, by omega⟩ k f) ((w :: L_locked).erase (v_of c).1) = 0 := by
      intro f hfc hfne k
      have hke := hkey_eq c f hfc hfne j k
      have hjc : j ≠ c := fun h => hj (h ▸ hc)
      rw [hW0 k, zero_mul, zero_add, if_neg (by intro h; exact hjc h.1)] at hke
      exact (mul_eq_zero.mp hke).resolve_left hWjc_nz
    -- Now plug hpm_v0 into hkey_eq at (c, c) and (c', c') for f = fun _ => c!
    have hcc := hkey_eq c (fun _ => c) rfl (fun _ h => h.symm) c c
    rw [hpm_v0 (fun _ => c) rfl (fun _ h => h.symm) c, mul_zero, add_zero] at hcc
    have hP_cc_nz : pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => c)) L_locked ≠ 0 := by
      have h1 : W (mkEdge u w c c) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => c)) L_locked = 1 := by
        simpa using hcc
      exact right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
    -- Therefore for ALL (x, y) ≠ (c, c), W (mkEdge u w x y) = 0!
    have hW_only_cc : ∀ x y : Fin D, (x ≠ c ∨ y ≠ c) → W (mkEdge u w x y) = 0 := by
      intro x y hxy
      have hke := hkey_eq c (fun _ => c) rfl (fun _ h => h.symm) x y
      rw [hpm_v0 (fun _ => c) rfl (fun _ h => h.symm) y, mul_zero, add_zero,
          if_neg (by rintro ⟨rfl, rfl, _⟩; exact hxy.elim (fun h => h rfl) (fun h => h rfl))] at hke
      exact (mul_eq_zero.mp hke).resolve_right hP_cc_nz
    have hW_cc_nz : W (mkEdge u w c c) ≠ 0 := by
      have h1 : W (mkEdge u w c c) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => c)) L_locked = 1 := by
        simpa using hcc
      exact left_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
    -- Now use hrank1_of_mem c' hc': W(u, w) - γ E_{c', c'} = -(u' v'^T) has 2x2 minor 0 on {c, c'} × {c, c'}!
    obtain ⟨γ, hγ, u', v', h'⟩ := hrank1_of_mem c' hc'
    have hdet0 : (W (mkEdge u w c c) - (if c = c' ∧ c = c' then γ else 0)) *
        (W (mkEdge u w c' c') - (if c' = c' ∧ c' = c' then γ else 0)) =
        (W (mkEdge u w c c') - (if c = c' ∧ c' = c' then γ else 0)) *
        (W (mkEdge u w c' c) - (if c' = c' ∧ c = c' then γ else 0)) := by
      rw [h', h', h', h']; ring
    simp only [hcc'.symm, hcc', and_self, and_false, false_and, ↓reduceIte, sub_zero,
      hW_only_cc c' c' (Or.inl hcc'), hW_only_cc c c' (Or.inr hcc'), hW_only_cc c' c (Or.inl hcc'),
      zero_sub, mul_zero, mul_neg, neg_eq_zero] at hdet0
    exact mul_ne_zero hW_cc_nz hγ hdet0
  · -- (4) If W (mkEdge u w) = 0, then S_act = ∅!
    intro hW0
    ext c
    simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨j, k, hjk⟩, _⟩
    exact hjk (hW0 j k)
