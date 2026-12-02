-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.complex_refinement
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:08:08.445158+00:00
-- url     : https://prove2.me/submissions/c550e691-7f7d-432d-915b-aaabe4fb8520

import Definitions.hex_66.hex_4b.Def_HodgeComputerFormal_CechDeRham_Complex

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ComplexRefinementProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Concatenation of `(α : Fin (b+1) → Fin U.m)` and `(ρ ∘ β : Fin (a+1) → Fin U.m)` into
`Fin ((b + a + 1) + 1) → Fin U.m`. -/
private def concatTuple {m a b : ℕ} (α : Fin (b + 1) → Fin m) (γ : Fin (a + 1) → Fin m) :
    Fin ((b + a + 1) + 1) → Fin m :=
  fun k => if h : k.1 < b + 1 then α ⟨k.1, h⟩ else γ ⟨k.1 - (b + 1), by omega⟩

private lemma concatTuple_le {U V : FinAffineCover X} (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j, V.open_ j ≤ U.open_ (ρ j)) {a b : ℕ}
    (β : Fin (a + 1) → Fin V.m) (α : Fin (b + 1) → Fin U.m) :
    V.inter β ⊓ U.inter α ≤ U.inter (concatTuple α (ρ ∘ β)) := by
  refine le_iInf fun k => ?_
  dsimp only [concatTuple]
  split_ifs with hk
  · exact inf_le_right.trans (opensInter_le U.open_ α ⟨k.1, hk⟩)
  · exact inf_le_left.trans ((opensInter_le V.open_ β ⟨k.1 - (b + 1), by omega⟩).trans (hρ _))

private lemma concatTuple_face_left {m a b : ℕ} (α : Fin (b + 2) → Fin m)
    (γ : Fin (a + 1) → Fin m) (i : Fin (b + 2)) :
    concatTuple α γ ∘ (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)).succAbove =
      concatTuple (α ∘ i.succAbove) γ ∘ finCongr (by omega) := by
  funext k
  dsimp only [Function.comp_apply, concatTuple, finCongr, Equiv.coe_fn_mk]
  by_cases hki : k.1 < i.1
  · have hlt_cast : k.castSucc < (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)) := hki
    have hlt_b : k.1 < b + 1 := by omega
    have hlt_b2 : k.1 < b + 1 + 1 := by omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_cast]
    simp only [Fin.val_castSucc, Fin.val_cast, hlt_b2, hlt_b, ↓reduceDIte]
    have hlt_i : (⟨k.1, hlt_b⟩ : Fin (b + 1)).castSucc < i := hki
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_i]
    rfl
  · have hge_cast : (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)) ≤ k.castSucc :=
      Nat.le_of_not_lt hki
    rw [Fin.succAbove_of_le_castSucc _ _ hge_cast]
    by_cases hkb : k.1 < b + 1
    · have hkb2 : k.1 + 1 < b + 1 + 1 := by omega
      simp only [Fin.val_succ, Fin.val_cast, hkb2, hkb, ↓reduceDIte]
      have hge_i : i ≤ (⟨k.1, hkb⟩ : Fin (b + 1)).castSucc := Nat.le_of_not_lt hki
      rw [Fin.succAbove_of_le_castSucc _ _ hge_i]
      rfl
    · have hkb2 : ¬ (k.1 + 1 < b + 1 + 1) := by omega
      simp only [Fin.val_succ, Fin.val_cast, hkb2, hkb, ↓reduceDIte]
      congr 1; apply Fin.ext; change k.1 + 1 - (b + 1 + 1) = k.1 - (b + 1); omega

private lemma concatTuple_face_right {m a b : ℕ} (α : Fin (b + 1) → Fin m)
    (γ : Fin (a + 2) → Fin m) (j : Fin (a + 2)) :
    concatTuple α γ ∘
      (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)).succAbove =
      concatTuple α (γ ∘ j.succAbove) := by
  funext k
  dsimp only [Function.comp_apply, concatTuple]
  by_cases hkb : k.1 < b + 1
  · have hlt : k.castSucc < (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) := by
      change k.1 < (b + 1) + j.1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp only [Fin.val_castSucc, hkb, ↓reduceDIte]
  · by_cases hkj : k.1 - (b + 1) < j.1
    · have hlt : k.castSucc < (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) := by
        change k.1 < (b + 1) + j.1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      simp only [Fin.val_castSucc, hkb, ↓reduceDIte]
      have hlt_j : (⟨k.1 - (b + 1), by omega⟩ : Fin (a + 1)).castSucc < j := hkj
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt_j]
      rfl
    · have hge : (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) ≤ k.castSucc := by
        change (b + 1) + j.1 ≤ k.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hkb2 : ¬ (k.1 + 1 < b + 1) := by omega
      simp only [Fin.val_succ, hkb2, hkb, ↓reduceDIte]
      have hge_j : j ≤ (⟨k.1 - (b + 1), by omega⟩ : Fin (a + 1)).castSucc := Nat.le_of_not_lt hkj
      rw [Fin.succAbove_of_le_castSucc _ _ hge_j]
      congr 1; ext; simp only [Fin.val_succ]; omega

private lemma concatTuple_face_zero_left {m a : ℕ} (α : Fin 1 → Fin m)
    (γ : Fin (a + 1) → Fin m) :
    concatTuple α γ ∘ (0 : Fin ((0 + a + 1) + 1)).succAbove = γ ∘ finCongr (by omega) := by
  funext k
  simp only [Function.comp_apply, concatTuple, Fin.succAbove_zero, Fin.val_succ, finCongr,
    Equiv.coe_fn_mk]
  have h : ¬ (k.1 + 1 < 0 + 1) := by omega
  simp only [h, ↓reduceDIte]
  congr 1

private lemma concatTuple_face_zero_right {m b : ℕ} (α : Fin (b + 1) → Fin m)
    (γ : Fin 1 → Fin m) :
    concatTuple α γ ∘ (Fin.last (b + 1) : Fin ((b + 0 + 1) + 1)).succAbove = α := by
  funext k
  simp only [Function.comp_apply, concatTuple, Fin.succAbove_last, Fin.val_castSucc, k.2,
    ↓reduceDIte]

/-- Dependent Čech restriction congruence across an equality of degrees `hq : q₁ = q₂`. -/
private lemma deRhamSecRes_cech_congr_eq {U : FinAffineCover X} {m p q₁ q₂ : ℕ}
    (c : (cechDeRhamBicomplex sX U).totObj m) (h₁ : PLift (p + q₁ = m)) (h₂ : PLift (p + q₂ = m))
    (hq : q₁ = q₂) {α₁ : Fin (q₁ + 1) → Fin U.m} {α₂ : Fin (q₂ + 1) → Fin U.m}
    (hα : α₁ = α₂ ∘ finCongr (by omega))
    {W : X.Opens} (hle₁ : W ≤ U.inter α₁) (hle₂ : W ≤ U.inter α₂) :
    deRhamSecRes sX hle₁ p (c p q₁ h₁ α₁) = deRhamSecRes sX hle₂ p (c p q₂ h₂ α₂) := by
  subst hq
  have hh : h₁ = h₂ := by cases h₁; cases h₂; rfl
  subst hh
  have hα' : α₁ = α₂ := by funext k; simpa using congrFun hα k
  exact deRhamSecRes_cech_congr sX U.open_ (c p q₁ h₁) hα' hle₁ hle₂

/-- Degree-`m + 1 → m` prism homotopy linear map `H : C(U)^{m+1} →ₗ[K] Tot(E(V, U))^m`. -/
def refinementHomotopyLin (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (m : ℕ) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) →ₗ[K] (doubleCechBicomplex sX V U).totObj m where
  toFun c r' b' hrb' p a' hpa' β α :=
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    (-1 : ℤ) ^ (p + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) p
        (c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)))
  map_add' c₁ c₂ := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    change (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₁ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)) +
            c₂ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) =
      (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₁ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) +
      (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₂ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)))
    rw [map_add, smul_add]
  map_smul' k c := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    change (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (k • c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) =
      k • ((-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))))
    rw [map_smul, smul_comm]

/-- Sign helpers for the prism homotopy `refinementHomotopy`. -/
private lemma prism_sgn_dH (p b' a' : ℕ) :
    (-1 : ℤ) ^ (p + b' * a' + b') * (-1 : ℤ) ^ p = (-1 : ℤ) ^ (b' * a' + b') := by
  rw [← pow_add]
  have h1 : p + b' * a' + b' + p = (b' * a' + b') + 2 * p := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma prism_sgn_V (p b' a'' : ℕ) :
    (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p + b' * a'' + b') = (-1 : ℤ) ^ (b' * (a'' + 1)) := by
  rw [← pow_add]
  have h1 : p + (p + b' * a'' + b') = b' * (a'' + 1) + 2 * p := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma prism_sgn_U (p a' b'' : ℕ) :
    (-1 : ℤ) ^ (p + a') * (-1 : ℤ) ^ (p + b'' * a' + b'') =
      -(-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) := by
  rw [← pow_add]
  have h1 : p + a' + (p + b'' * a' + b'') + 1 = ((b'' + 1) * a' + (b'' + 1)) + 2 * p := by ring
  have h2 : (-1 : ℤ) ^ (p + a' + (p + b'' * a' + b'')) * (-1 : ℤ) =
      (-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) := by
    rw [← pow_succ, h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
  linarith

/-- Degree-`n → n - 1` prism homotopy map for `refinementHomotopy`. -/
private def refinementHomotopyMap (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    ∀ n : ℤ, (cechDeRhamComplex sX U).obj n →ₗ[K] (doubleCechBicomplex sX V U).tot.obj (n - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
      ((doubleCechBicomplex sX V U).tot.objEq
        (Int.add_sub_cancel (Int.ofNat m) 1).symm).toLinearMap.comp
        (refinementHomotopyLin sX U V ρ hρ m)
  | Int.negSucc _ => 0

/-- Top-level helper for the `d_dR` term in `refinementHomotopy` (avoids stuck inline dependent match). -/
private def prismTDR {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m b' a' : ℕ} (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (p : ℕ) → p + a' + b' = m → deRhamSec sX (V.inter β ⊓ U.inter α) p
  | 0, _ => 0
  | p' + 1, h => (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
        (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β))))

private lemma prism_hDR_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r0 p' a' b' : ℕ} (hr0 : p' + a' = r0) (h : (p' + 1) + a' + b' = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c
        r0 b' ⟨by omega⟩ p' a' ⟨hr0⟩ β α) =
      -prismTDR sX U V ρ hρ c β α (p' + 1) h := by
  subst hr0
  change deRhamDiff K _ p' ((-1 : ℤ) ^ (p' + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) p'
        (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β)))) =
    -((-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
        (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β)))))
  rw [map_zsmul, ← deRhamMap_diff]
  have h1 : (p' + 1) + b' * a' + b' = (p' + b' * a' + b') + 1 := by ring
  rw [h1, pow_succ, mul_neg_one, neg_smul, neg_neg]

private lemma prism_hV_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r0 p a'' b' : ℕ} (hr0 : p + a'' = r0) (h : p + (a'' + 1) + b' = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a'' + 2) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (-1 : ℤ) ^ p •
      ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) p
          (refinementHomotopyLin sX U V ρ hρ m' c r0 b' ⟨by omega⟩
            p a'' ⟨hr0⟩ (β ∘ j.succAbove) α) =
      -((-1 : ℤ) ^ (b' * (a'' + 1) + 1) •
        ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
              (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                ⟨(b' + 1) + j.1, by omega⟩)) p
            (c p (b' + (a'' + 1)) ⟨by omega⟩
              (concatTuple α (ρ ∘ β) ∘ (⟨(b' + 1) + j.1, by omega⟩ :
                Fin ((b' + (a'' + 1) + 1) + 1)).succAbove))) := by
  subst hr0
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (-1 : ℤ) ^ p • ((-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) p
        ((-1 : ℤ) ^ (p + b' * a'' + b') •
          deRhamSecRes sX (concatTuple_le ρ hρ (β ∘ j.succAbove) α) p
            (c p (b' + a'' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β ∘ j.succAbove))))) = _
  rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ j.1), smul_smul, prism_sgn_V]
  congr 2
  exact deRhamSecRes_cech_congr sX U.open_ (c p (b' + a'' + 1) ⟨by omega⟩)
    (concatTuple_face_right α (ρ ∘ β) j).symm _ _

private lemma prism_hU_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r' p a' b'' : ℕ} (hr' : p + a' = r') (h : p + a' + (b'' + 1) = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b'' + 2) → Fin U.m) :
    (-1 : ℤ) ^ r' •
      ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
          (refinementHomotopyLin sX U V ρ hρ m' c r' b'' ⟨by omega⟩
            p a' ⟨hr'⟩ β (α ∘ i.succAbove)) =
      -((-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) •
        ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
              (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                (Fin.castLE (by omega) i))) p
            (c p ((b'' + 1) + a') ⟨by omega⟩
              (concatTuple α (ρ ∘ β) ∘ (Fin.castLE (by omega) i).succAbove))) := by
  subst hr'
  rw [← neg_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℤ) ^ (p + a') • ((-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
        ((-1 : ℤ) ^ (p + b'' * a' + b'') •
          deRhamSecRes sX (concatTuple_le ρ hρ β (α ∘ i.succAbove)) p
            (c p (b'' + a' + 1) ⟨by omega⟩ (concatTuple (α ∘ i.succAbove) (ρ ∘ β))))) = _
  rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ i.1), smul_smul, prism_sgn_U]
  congr 2
  exact (deRhamSecRes_cech_congr_eq sX (p := p) (q₁ := (b'' + 1) + a') (q₂ := b'' + a' + 1)
    c ⟨by omega⟩ ⟨by omega⟩ (by omega) (concatTuple_face_left α (ρ ∘ β) i) _ _).symm

private def prismTLeft {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m p a' b' : ℕ} (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    deRhamSec sX (V.inter β ⊓ U.inter α) p :=
  (-1 : ℤ) ^ (b' * a' + b') •
    ∑ i : Fin (b' + 1), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
          (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
            (Fin.castLE (by omega) i))) p
        (c p (b' + a') ⟨by omega⟩
          (concatTuple α (ρ ∘ β) ∘ (Fin.castLE (by omega) i).succAbove))

private def prismTRight {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m p a' b' : ℕ} (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    deRhamSec sX (V.inter β ⊓ U.inter α) p :=
  (-1 : ℤ) ^ (b' * a' + 1) •
    ∑ j : Fin (a' + 1), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
          (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
            ⟨(b' + 1) + j.1, by omega⟩)) p
        (c p (b' + a') ⟨by omega⟩
          (concatTuple α (ρ ∘ β) ∘ (⟨(b' + 1) + j.1, by omega⟩ :
            Fin ((b' + a' + 1) + 1)).succAbove))

private lemma fin_sum_split_add {M : Type*} [AddCommGroup M] (b' a' : ℕ)
    (g : Fin ((b' + a' + 1) + 1) → M) :
    ∑ k : Fin ((b' + a' + 1) + 1), g k =
      (∑ i : Fin (b' + 1), g (Fin.castLE (by omega) i)) +
      (∑ j : Fin (a' + 1), g ⟨(b' + 1) + j.1, by omega⟩) := by
  let e : Fin (b' + 1) ⊕ Fin (a' + 1) ≃ Fin ((b' + a' + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e (fun z => g (e z)) g (fun _ => rfl), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (by simp [e]))
  · refine Finset.sum_congr rfl fun j _ => congrArg g (Fin.ext (by simp [e]))

private lemma refinementHomotopy_hcech_split (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m p a' b' : ℕ) (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (-1 : ℤ) ^ (p + b' * a' + b') • (-1 : ℤ) ^ p •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) p
        (cechDiff sX U.open_ p (b' + a') (c p (b' + a') ⟨by omega⟩)
          (concatTuple α (ρ ∘ β))) =
    prismTLeft sX U V ρ hρ htot c β α + prismTRight sX U V ρ hρ htot c β α := by
  rw [smul_smul, prism_sgn_dH]
  change (-1 : ℤ) ^ (b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) p
      (∑ k : Fin ((b' + a' + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β)) k) p
          (c p (b' + a') ⟨by omega⟩ (concatTuple α (ρ ∘ β) ∘ k.succAbove))) = _
  rw [map_sum]
  simp_rw [map_zsmul, deRhamSecRes_comp_apply]
  rw [fin_sum_split_add b' a', smul_add]
  congr 1
  dsimp only [prismTRight]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
  have h2 : b' * a' + b' + (b' + 1 + j.1) = (b' * a' + 1 + j.1) + 2 * b' := by ring
  rw [h2, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma refinementHomotopy_hHd (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m r' b' : ℕ) (hrb' : PLift (r' + b' = m))
    (p a' : ℕ) (hpa' : PLift (p + a' = r')) (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    ((doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
      (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
        ((cechDeRhamComplex sX U).d (Int.ofNat m) c))) r' b' hrb' p a' hpa' β α =
    prismTDR sX U V ρ hρ c β α p htot +
      prismTLeft sX U V ρ hρ htot c β α +
      prismTRight sX U V ρ hρ htot c β α := by
  have hobjEq_cancel : ∀ {i j : ℤ} (h1 : i = j) (h2 : j = i)
      (x : (doubleCechBicomplex sX V U).tot.obj i),
      (doubleCechBicomplex sX V U).tot.objEq h2
        ((doubleCechBicomplex sX V U).tot.objEq h1 x) = x := by
    intro i j h1 h2 x; subst h1; rfl
  have hcancel :
      (doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
        (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
          ((cechDeRhamComplex sX U).d (Int.ofNat m) c)) =
      refinementHomotopyLin sX U V ρ hρ m ((cechDeRhamBicomplex sX U).totD m c) :=
    hobjEq_cancel (Int.add_sub_cancel (Int.ofNat m) 1).symm
      (add_sub_cancel_right (Int.ofNat m) 1) _
  rw [hcancel]
  have hcech_split := refinementHomotopy_hcech_split sX U V ρ hρ m p a' b' htot c β α
  dsimp only [refinementHomotopyLin, LinearMap.coe_mk, AddHom.coe_mk]
  cases p with
  | zero =>
    change (-1 : ℤ) ^ (0 + b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) 0
        ((cechDeRhamBicomplex sX U).totD m c 0 (b' + a' + 1) ⟨by omega⟩
          (concatTuple α (ρ ∘ β))) =
      0 + prismTLeft sX U V ρ hρ htot c β α + prismTRight sX U V ρ hρ htot c β α
    conv_rhs => rw [zero_add]
    rw [KBicomplex.totD_zero_succ]
    change (-1 : ℤ) ^ (0 + b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) 0
        (cechDiff sX U.open_ 0 (b' + a') (c 0 (b' + a') ⟨by omega⟩)
          (concatTuple α (ρ ∘ β))) =
      prismTLeft sX U V ρ hρ htot c β α + prismTRight sX U V ρ hρ htot c β α
    simpa using hcech_split
  | succ p' =>
    change (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
          ((cechDeRhamBicomplex sX U).totD m c (p' + 1) (b' + a' + 1) ⟨by omega⟩
            (concatTuple α (ρ ∘ β))) = _
    rw [KBicomplex.totD_succ_succ]
    change (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
          (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β))) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) (b' + a')
              (c (p' + 1) (b' + a') ⟨by omega⟩) (concatTuple α (ρ ∘ β))) = _
    rw [map_add, map_zsmul, smul_add,
      add_assoc (prismTDR sX U V ρ hρ c β α (p' + 1) htot)
        (prismTLeft sX U V ρ hρ htot c β α) (prismTRight sX U V ρ hρ htot c β α)]
    exact congrArg (prismTDR sX U V ρ hρ c β α (p' + 1) htot + ·) hcech_split

private lemma refinementHomotopy_hdH (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m r' b' : ℕ) (hrb' : PLift (r' + b' = m))
    (p a' : ℕ) (hpa' : PLift (p + a' = r')) (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    ((doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat m) 1)
      (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m) c)) r' b' hrb' p a' hpa' β α =
    (-prismTDR sX U V ρ hρ c β α p htot) +
    (if a' = 0 then 0 else -prismTRight sX U V ρ hρ htot c β α) +
    (if b' = 0 then 0 else -prismTLeft sX U V ρ hρ htot c β α) := by
  have hrb'd : r' + b' = m := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  have hdEq_objEq : ∀ {i j k : ℤ} (h1 : i = j) (h2 : j + 1 = k) (h3 : i + 1 = k)
      (x : (doubleCechBicomplex sX V U).tot.obj i),
      (doubleCechBicomplex sX V U).tot.dEq h2
        ((doubleCechBicomplex sX V U).tot.objEq h1 x) =
      (doubleCechBicomplex sX V U).tot.dEq h3 x := by
    intro i j k h1 h2 h3 x; subst h1; subst h2; rfl
  cases m with
  | zero =>
    have hp0 : p = 0 := by omega
    have ha0 : a' = 0 := by omega
    have hb0 : b' = 0 := by omega
    subst hp0; subst ha0; subst hb0
    change (0 : deRhamSec sX (V.inter β ⊓ U.inter α) 0) = (-0) + 0 + 0
    simp
  | succ m' =>
    have hstep :
        (doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1)
          (refinementHomotopyMap sX U V ρ hρ (Int.ofNat (m' + 1)) c) =
        (doubleCechBicomplex sX V U).totD m' (refinementHomotopyLin sX U V ρ hρ m' c) :=
      hdEq_objEq (Int.add_sub_cancel (Int.ofNat m') 1).symm
        (sub_add_cancel (Int.ofNat (m' + 1)) 1) rfl _
    rw [hstep]
    cases r' with
    | zero =>
      have hp0 : p = 0 := by omega
      have ha0 : a' = 0 := by omega
      subst hp0; subst ha0
      cases b' with
      | zero => omega
      | succ b'' =>
        rw [KBicomplex.totD_zero_succ]
        have hU := prism_hU_neg sX U V ρ hρ (r' := 0) rfl htot c β α
        change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (refinementHomotopyLin sX U V ρ hρ m' c 0 b'' ⟨by omega⟩ 0 0 hpa' β
                (α ∘ i.succAbove)) = _
        simpa [prismTDR, prismTLeft, prismTRight] using hU
    | succ r0 =>
      have hr0eq : p + a' = r0 + 1 := hpa'd
      cases b' with
      | zero =>
        rw [KBicomplex.totD_succ_zero]
        simp only [↓reduceIte, add_zero]
        cases p with
        | zero =>
          cases a' with
          | zero => omega
          | succ a'' =>
            have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            rw [pow_zero, one_zsmul] at hV
            change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
                  (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩ 0 a'' ⟨by omega⟩
                    (β ∘ j.succAbove) α) =
              -prismTDR sX U V ρ hρ c β α 0 htot + -prismTRight sX U V ρ hρ htot c β α
            dsimp only [prismTDR, prismTRight]
            conv_rhs => rw [neg_zero, zero_add]
            exact hV
        | succ p' =>
          cases a' with
          | zero =>
            have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                p' 0 ⟨by omega⟩ β α) = -prismTDR sX U V ρ hρ c β α (p' + 1) htot + 0
            conv_rhs => rw [add_zero]
            exact hDR
          | succ a'' =>
            have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                  p' (a'' + 1) ⟨by omega⟩ β α) +
                (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                  deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
                    (p' + 1) (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                      (p' + 1) a'' ⟨by omega⟩ (β ∘ j.succAbove) α) =
              -prismTDR sX U V ρ hρ c β α (p' + 1) htot + -prismTRight sX U V ρ hρ htot c β α
            rw [hDR, hV]; rfl
      | succ b'' =>
        rw [KBicomplex.totD_succ_succ]
        have hU := prism_hU_neg sX U V ρ hρ (r' := r0 + 1) hr0eq htot c β α
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        change (doubleCechBicomplex sX V U).dH r0 (b'' + 1)
              (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩) p a' hpa' β α +
            (-1 : ℤ) ^ (r0 + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
                (refinementHomotopyLin sX U V ρ hρ m' c (r0 + 1) b'' ⟨by omega⟩
                  p a' hpa' β (α ∘ i.succAbove)) =
          (-prismTDR sX U V ρ hρ c β α p htot +
            if a' = 0 then 0 else -prismTRight sX U V ρ hρ htot c β α) +
            -prismTLeft sX U V ρ hρ htot c β α
        rw [hU]
        congr 1
        cases p with
        | zero =>
          cases a' with
          | zero => omega
          | succ a'' =>
            have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
                  (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩ 0 a''
                    ⟨by omega⟩ (β ∘ j.succAbove) α) = _
            simpa [prismTDR, prismTRight] using hV
        | succ p' =>
          cases a' with
          | zero =>
            have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1)
                ⟨by omega⟩ p' 0 ⟨by omega⟩ β α) = -prismTDR sX U V ρ hρ c β α (p' + 1) htot + 0
            conv_rhs => rw [add_zero]
            exact hDR
          | succ a'' =>
            have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1)
                  ⟨by omega⟩ p' (a'' + 1) ⟨by omega⟩ β α) +
                (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                  deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
                    (p' + 1) (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩
                      (p' + 1) a'' ⟨by omega⟩ (β ∘ j.succAbove) α) =
              -prismTDR sX U V ρ hρ c β α (p' + 1) htot + -prismTRight sX U V ρ hρ htot c β α
            rw [hDR, hV]; rfl

private lemma refinementHomotopy_hf1 (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m r' b' : ℕ) (hrb' : PLift (r' + b' = m))
    (p a' : ℕ) (hpa' : PLift (p + a' = r')) (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ)).f (Int.ofNat m) c)
      r' b' hrb' p a' hpa' β α =
    if b' = 0 then prismTLeft sX U V ρ hρ htot c β α else 0 := by
  have hrb'd : r' + b' = m := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  cases b' with
  | succ b'' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
  | zero =>
    simp only [↓reduceIte]
    have hr'm : r' = m := by omega
    subst hr'm
    change deRhamSecRes sX inf_le_left p
        ((refinementMap sX U V ρ hρ).f (Int.ofNat r') c p a' hpa' β) =
      prismTLeft sX U V ρ hρ htot c β α
    rw [refinementMap_apply]
    have hcomp := deRhamSecRes_comp_apply sX
      (inf_le_left (a := V.inter β) (b := U.inter α))
      ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
        V.inter β ≤ opensInter U.open_ (ρ ∘ β))
      p (c p a' hpa' (ρ ∘ β))
    refine hcomp.trans ?_
    dsimp only [prismTLeft]
    rw [Fin.sum_univ_one]
    simp only [zero_mul, add_zero, pow_zero, one_zsmul, Fin.val_zero]
    exact (deRhamSecRes_cech_congr_eq sX c ⟨by omega⟩ ⟨by omega⟩ (by omega)
      (concatTuple_face_zero_left α (ρ ∘ β)) _ _).symm

private lemma refinementHomotopy_hf2 (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m r' b' : ℕ) (hrb' : PLift (r' + b' = m))
    (p a' : ℕ) (hpa' : PLift (p + a' = r')) (htot : p + a' + b' = m)
    (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)).f (Int.ofNat m) c)
      r' b' hrb' p a' hpa' β α =
    if a' = 0 then -prismTRight sX U V ρ hρ htot c β α else 0 := by
  have hrb'd : r' + b' = m := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  cases a' with
  | succ a'' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    change (-1 : ℤ) ^ (b' * (a'' + 1)) •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p 0 = 0
    rw [map_zero, smul_zero]
  | zero =>
    simp only [↓reduceIte]
    have hpr' : p = r' := by omega
    subst hpr'
    have hm : p + b' = m := by omega
    subst hm
    change (-1 : ℤ) ^ (b' * 0) •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (deRhamSecRes sX inf_le_left p (c p b' ⟨rfl⟩ α)) =
      -prismTRight sX U V ρ hρ htot c β α
    rw [mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
    dsimp only [prismTRight]
    rw [Fin.sum_univ_one]
    simp only [mul_zero, zero_add, pow_one, Fin.val_zero, pow_zero, one_zsmul, neg_smul,
      neg_neg]
    have hlast : (⟨b' + 1 + 0, by omega⟩ : Fin ((b' + 0 + 1) + 1)) = Fin.last (b' + 1) :=
      Fin.ext (by simp)
    have hface : concatTuple α (ρ ∘ β) ∘ (⟨b' + 1 + 0, by omega⟩ :
        Fin ((b' + 0 + 1) + 1)).succAbove = α := by
      rw [hlast]; exact concatTuple_face_zero_right α (ρ ∘ β)
    exact (deRhamSecRes_cech_congr sX U.open_ (c p b' ⟨rfl⟩) hface _ _).symm

/-- **Prism Homotopy for Refinements:** If `ρ : Fin V.m → Fin U.m` refines `U` (`V_j ≤ U_{ρ j}`),
then `doubleCechIncl V U ∘ refinementMap ρ` and `doubleCechSwap U V ∘ doubleCechIncl U V`
are chain homotopic! -/
def refinementHomotopy (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    KHomotopy
      ((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ))
      ((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)) where
  h := refinementHomotopyMap sX U V ρ hρ
  eq := fun n => match n with
    | Int.negSucc _ => fun _ => rfl
    | Int.ofNat m => fun (c : (cechDeRhamBicomplex sX U).totObj m) => by
      funext r' b' hrb' p a' hpa' β α
      have hrb'd : r' + b' = m := hrb'.down
      have hpa'd : p + a' = r' := hpa'.down
      have htot : p + a' + b' = m := by omega
      have hHd := refinementHomotopy_hHd sX U V ρ hρ m r' b' hrb' p a' hpa' htot c β α
      have hdH := refinementHomotopy_hdH sX U V ρ hρ m r' b' hrb' p a' hpa' htot c β α
      have hf1 := refinementHomotopy_hf1 sX U V ρ hρ m r' b' hrb' p a' hpa' htot c β α
      have hf2 := refinementHomotopy_hf2 sX U V ρ hρ m r' b' hrb' p a' hpa' htot c β α
      change (((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ)).f (Int.ofNat m) c)
          r' b' hrb' p a' hpa' β α -
        (((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)).f (Int.ofNat m) c)
          r' b' hrb' p a' hpa' β α =
        ((doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m) c)) r' b' hrb' p a' hpa' β α +
          ((doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
              ((cechDeRhamComplex sX U).d (Int.ofNat m) c))) r' b' hrb' p a' hpa' β α
      rw [hf1, hf2, hdH, hHd]
      cases a' <;> cases b' <;> simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false] <;> abel

/-- **Refinement-Cover Consistency:** Any refinement map `ρ : V → U` induces the canonical
cover-independence isomorphism `coverIso sX U V` on cohomology! -/
theorem refinementMap_mapH_eq_coverIso [X.IsSeparated] (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (n : ℤ) :
    (refinementMap sX U V ρ hρ).mapH n = (coverIso sX U V n).toLinearMap := by
  have hH := (refinementHomotopy sX U V ρ hρ).mapH_eq n
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hH
  refine LinearMap.ext fun x => ?_
  apply (doubleCechIncl_isQuasiIso sX V U n).1
  have hx := LinearMap.congr_fun hH x
  simp only [LinearMap.comp_apply] at hx
  rw [hx]
  change (doubleCechSwap sX U V).mapH n ((doubleCechIncl sX U V).mapH n x) =
    (doubleCechIncl_isQuasiIso sX V U).equiv n
      (((doubleCechIncl_isQuasiIso sX V U).equiv n).symm
        ((doubleCechSwap sX U V).mapH n ((doubleCechIncl sX U V).mapH n x)))
  exact ((doubleCechIncl_isQuasiIso sX V U).equiv n).apply_symm_apply _ |>.symm

lemma coverIso_self [X.IsSeparated] (U : FinAffineCover X) (n : ℤ) :
    coverIso sX U U n = LinearEquiv.refl K _ := by
  ext x
  have h := LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sX U U id (fun _ => le_refl _) n) x
  rw [refinementMap_id, KChainMap.mapH_id] at h
  exact h.symm

lemma coverIso_symm [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).symm = coverIso sX V U n := by
  ext y
  apply (coverIso sX U V n).injective
  rw [LinearEquiv.apply_symm_apply]
  -- Unfold both `coverIso`s via `doubleCechSwap_comp_self`!
  simp only [coverIso, LinearEquiv.trans_apply]
  have hL : (doubleCechSwap sX U V).mapH n ((doubleCechSwap sX V U).mapH n
      ((doubleCechIncl sX V U).mapH n y)) = (doubleCechIncl sX V U).mapH n y := by
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX U V) (doubleCechSwap sX V U) n).symm
      ((doubleCechIncl sX V U).mapH n y)
    rw [doubleCechSwap_comp_self, KChainMap.mapH_id] at h1
    exact h1
  change y = ((doubleCechIncl_isQuasiIso sX V U).equiv n).symm
      ((doubleCechSwap sX U V).mapH n
        (((doubleCechIncl_isQuasiIso sX U V).equiv n)
          (((doubleCechIncl_isQuasiIso sX U V).equiv n).symm
            ((doubleCechSwap sX V U).mapH n ((doubleCechIncl sX V U).mapH n y)))))
  rw [LinearEquiv.apply_symm_apply, hL]
  exact (((doubleCechIncl_isQuasiIso sX V U).equiv n).symm_apply_apply y).symm

end ComplexRefinementProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.ComplexRefinementBundle.{u} where
  refinementMap_mapH_eq_coverIso := @HodgeComputer.CechDeRham.refinementMap_mapH_eq_coverIso.{u}
  coverIso_self := @HodgeComputer.CechDeRham.coverIso_self.{u}
  coverIso_symm := @HodgeComputer.CechDeRham.coverIso_symm.{u}
