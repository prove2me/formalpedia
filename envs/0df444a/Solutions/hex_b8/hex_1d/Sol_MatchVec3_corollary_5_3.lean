-- Prove2me | solution 1 for MatchVec3.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:08:20.360775+00:00
-- url     : https://prove2.me/submissions/09c1b97f-d3ea-4883-b5d8-de0f57ecf2b0

import Mathlib
import Definitions.hex_26.hex_bb.Def_MatchVec3_minEntropy
import Definitions.hex_57.hex_14.Def_MatchVec3_sumDist
import Theorems.hex_72.hex_fc.Thm_MatchVec3_beta_count_ne
import Theorems.hex_7e.hex_1b.Thm_MatchVec3_hypergraph_count
import Theorems.hex_d7.hex_9d.Thm_MatchVec3_degree_le_fiberMax

open MatchVec3 Finset
open scoped BigOperators

namespace MatchVec3Entropy

/-- Dividing the integer inner products by `p^(a-1)` on their common lattice
exposes the beta indicator as a dot product over `ZMod p`. -/
private lemma betaFeatures {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) :
    ∃ (r : ℕ) (X Y : Fin K → Fin r → ZMod p), r ≤ n ∧
      ∀ i j, X i ⬝ᵥ Y j = if U i ⬝ᵥ V j = β then 1 else 0 := by
  classical
  let _ : Fact p.Prime := ⟨hstr.p_prime⟩
  have hm0 : m ≠ 0 := by
    rw [hstr.m_eq]; exact mul_ne_zero (pow_ne_zero _ hstr.p_prime.ne_zero)
      (pow_ne_zero _ hstr.q_prime.ne_zero)
  let _ : NeZero m := ⟨hm0⟩
  have ha : a - 1 + 1 = a := Nat.sub_add_cancel hstr.a_pos
  have hpa : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, ha]
  let D : ℤ := (p ^ (a - 1) : ℕ)
  have hD : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (pow_ne_zero (a - 1) hstr.p_prime.ne_zero)
  have hm : (m : ℤ) = (p : ℤ) * D * (q ^ b : ℕ) := by
    rw [hstr.m_eq, hpa]
    push_cast
    simp [D, mul_comm]
  let v : Fin K → Fin n → ℤ := fun j k => (V j k).val
  let u : Fin K → Fin n → ℤ := fun i k => (U i k).val
  have hcast (i j : Fin K) : ((u i ⬝ᵥ v j : ℤ) : ZMod m) = U i ⬝ᵥ V j := by
    simp [dotProduct, u, v]
  have hdiff (i j : Fin K) : (m : ℤ) ∣ (u i ⬝ᵥ v j) - (U i ⬝ᵥ V j).val := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    rw [hcast]; simp
  have hDα : D ∣ (α.val : ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    exact dvd_trans (by
      rw [hpa]
      exact dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hstr.α_dvd)
  have hDβ : D ∣ (β.val : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_mul_right _ _) hstr.β_dvd)
  have hval (i j : Fin K) : D ∣ ((U i ⬝ᵥ V j).val : ℤ) := by
    by_cases e : i = j
    · subst j; simp [hfam.1]
    · rcases hoff i j e with e' | e' <;> rw [e']
      · exact hDα
      · exact hDβ
  have hmD : D ∣ (m : ℤ) := by rw [hm, mul_comm (p : ℤ) D, mul_assoc]; exact dvd_mul_right _ _
  have hu (i j : Fin K) : D ∣ u i ⬝ᵥ v j := by
    have h := dvd_add (dvd_trans hmD (hdiff i j)) (hval i j)
    rwa [sub_add_cancel] at h
  let pair (j : Fin K) : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => x ⬝ᵥ v j
      map_add' := fun x y => add_dotProduct x y (v j)
      map_smul' := by
        intro k x
        change (k • x) ⬝ᵥ v j = k • (x ⬝ᵥ v j)
        exact smul_dotProduct k x (v j) }
  let lattice : Submodule ℤ (Fin n → ℤ) := ⨅ j, Submodule.comap (pair j) (Ideal.span ({D} : Set ℤ) : Submodule ℤ ℤ)
  have hmem (x : Fin n → ℤ) : x ∈ lattice ↔ ∀ j, D ∣ x ⬝ᵥ v j := by
    simp only [lattice, Submodule.mem_iInf, Submodule.mem_comap]
    exact forall_congr' fun j => Ideal.mem_span_singleton
  let ui (i : Fin K) : lattice := ⟨u i, (hmem _).mpr (hu i)⟩
  obtain ⟨r, B⟩ := lattice.basisOfPid (Pi.basisFun ℤ (Fin n))
  have hr : r ≤ n := by
    simpa [Module.finrank_eq_card_basis B, Module.finrank_pi] using lattice.finrank_le
  let divided (j : Fin K) : lattice →+ ℤ :=
    { toFun := fun x => ((x : Fin n → ℤ) ⬝ᵥ v j) / D
      map_zero' := by simp
      map_add' := by
        intro x y
        change ((x.val + y.val) ⬝ᵥ v j) / D = _
        rw [add_dotProduct, Int.add_ediv_of_dvd_left ((hmem x.val).mp x.property j)] }
  have hdivide (i j : Fin K) :
      ((divided j (ui i) : ℤ) : ZMod p) = (((U i ⬝ᵥ V j).val : ℤ) / D : ℤ) := by
    change (((u i ⬝ᵥ v j) / D : ℤ) : ZMod p) = _
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    obtain ⟨c, hc⟩ := hdiff i j
    have hd := Int.sub_ediv_of_dvd (u i ⬝ᵥ v j) (hval i j)
    rw [hc, hm] at hd
    have hrw : (p : ℤ) * D * (q ^ b : ℕ) * c = D * ((p : ℤ) * ((q ^ b : ℕ) * c)) := by ring
    rw [hrw, Int.mul_ediv_cancel_left _ hD] at hd
    refine ⟨-((q ^ b : ℕ) * c), ?_⟩
    linarith
  have hα : ((((α.val : ℤ) / D : ℤ) : ZMod p)) = 0 := by
    obtain ⟨c, hc⟩ := hstr.α_dvd
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hc, hpa]
    push_cast
    have hre : (p : ℤ) ^ (a - 1) * p * (q : ℤ) ^ (b - 1) * c =
        D * ((p : ℤ) * ((q : ℤ) ^ (b - 1) * c)) := by simp only [D, Nat.cast_pow]; ring
    rw [hre, Int.mul_ediv_cancel_left _ hD]
    exact dvd_mul_right _ _
  let scale : ZMod p := ((β.val : ℤ) / D : ℤ)
  have hscale : scale ≠ 0 := by
    intro hs
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
    apply hstr.β_not_dvd
    apply Int.natCast_dvd_natCast.mp
    rw [← Int.ediv_mul_cancel hDβ, hpa, Nat.cast_mul]
    simpa only [mul_comm (β.val / D : ℤ) D] using mul_dvd_mul_left D hdiv
  have hβ0 : β ≠ 0 := by
    intro h
    apply hscale
    simp [scale, h]
  have hαβ : α ≠ β := by
    intro h
    apply hscale
    change (((β.val : ℤ) / D : ℤ) : ZMod p) = 0
    rwa [← h]
  refine ⟨r, fun i k => (B.repr (ui i) k : ℤ),
    fun j k => (divided j (B k) : ℤ) * scale⁻¹, hr, ?_⟩
  intro i j
  have hrepr : (∑ k, B.repr (ui i) k • B k) = ui i := B.sum_repr _
  have hexpand : (∑ k, (B.repr (ui i) k : ℤ) * divided j (B k)) = divided j (ui i) := by
    conv_rhs => rw [← hrepr, map_sum]
    simp [map_zsmul]
  simp only [dotProduct, ← mul_assoc, ← Finset.sum_mul, ← Int.cast_mul, ← Int.cast_sum,
    hexpand, hdivide]
  change (((((U i ⬝ᵥ V j).val : ℤ) / D : ℤ) : ZMod p) * scale⁻¹) =
    if U i ⬝ᵥ V j = β then 1 else 0
  by_cases e : i = j
  · subst j; simp [hfam.1 i, hβ0.symm]
  · rcases hoff i j e with h | h
    · rw [h, hα, if_neg hαβ, zero_mul]
    · rw [h, if_pos rfl]
      exact mul_inv_cancel₀ hscale

/-- A Boolean pattern is selected by a product of its positive and negative literals. -/
private lemma patternProduct {F : Type*} [Field F] [DecidableEq F] {L : ℕ} (z : Fin L → F)
    (hz : ∀ l, z l = 0 ∨ z l = 1) (S : Finset (Fin L)) :
    (∏ l, if l ∈ S then z l else 1 - z l) =
      if S = univ.filter (fun l => z l = 1) then 1 else 0 := by
  classical
  by_cases he : S = univ.filter (fun l => z l = 1)
  · rw [if_pos he, he]
    apply Finset.prod_eq_one
    intro l _
    rcases hz l with hl | hl <;> simp [hl]
  · rw [if_neg he]
    have hex : ∃ l : Fin L, ¬ (l ∈ S ↔ z l = 1) := by
      by_contra! hh
      exact he (Finset.ext fun l => by simpa using hh l)
    obtain ⟨l, hl⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    rcases hz l with h | h <;> by_cases hm : l ∈ S <;> simp_all

private lemma card_numbered_filter {T : Type*} {A : Finset T} {L : ℕ}
    (e : Fin L ≃ A) (P : T → Prop) [DecidablePred P] :
    (univ.filter fun l => P (e l).val).card = (A.filter P).card := by
  classical
  refine Finset.card_bij (fun l _ => (e l).val) ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_filter.mpr ⟨(e l).property, (Finset.mem_filter.mp hl).2⟩
  · intro l _ k _ h
    exact e.injective (Subtype.ext h)
  · intro j hj
    obtain ⟨hjA, hjP⟩ := Finset.mem_filter.mp hj
    refine ⟨e.symm ⟨j, hjA⟩, ?_, ?_⟩
    · simpa using hjP
    · simp

set_option maxHeartbeats 500000 in
/-- The Boolean tests on any disjoint subfamily form an identity matrix that
factors through tensor products of `r + 1` coordinates. -/
private lemma disjointFiberCard {m p q a b n K L : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) (hL : 0 < L)
    (x : Fin n → ZMod m) (M : Finset (Finset (Fin K)))
    (hM : M ⊆ fiber U L x)
    (hdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) : M.card ≤ (2 * (n + 1)) ^ L := by
  classical
  let _ : Fact p.Prime := ⟨hstr.p_prime⟩
  obtain ⟨r, X, Y, hr, hXY⟩ := betaFeatures hstr U V hfam hoff
  have hinfo (A : M) : A.val.card = L ∧ ∑ i ∈ A.val, U i = x := by
    simpa [fiber] using hM A.property
  let number (A : M) : Fin L ≃ A.val :=
    (Fintype.equivFinOfCardEq (by simpa using (hinfo A).1)).symm
  let pivot (A : M) : Fin K := (number A ⟨0, hL⟩).val
  let weight (A : M) := (A.val.filter fun j => U j ⬝ᵥ V (pivot A) = β).card
  let z (A B : M) (l : Fin L) : ZMod p := X (number B l).val ⬝ᵥ Y (pivot A)
  have hz (A B : M) (l : Fin L) : z A B l = 0 ∨ z A B l = 1 := by
    unfold z
    rw [hXY]
    split <;> simp
  have hweight (A B : M) :
      (univ.filter fun l => z A B l = 1).card = weight A ↔ A = B := by
    have hw : (univ.filter fun l => z A B l = 1).card =
        (B.val.filter fun j => U j ⬝ᵥ V (pivot A) = β).card := by
      have hfilter : (univ.filter fun l => z A B l = 1) =
          univ.filter (fun l => U (number B l).val ⬝ᵥ V (pivot A) = β) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, z, hXY]
        split <;> simp_all
      rw [hfilter]
      exact card_numbered_filter (number B) (fun j => U j ⬝ᵥ V (pivot A) = β)
    rw [hw]
    constructor
    · intro he
      by_contra hne
      have hv : A.val ≠ B.val := fun hv => hne (Subtype.ext hv)
      exact beta_count_ne hstr U V hfam hoff A.val B.val
        (hdisj _ A.property _ B.property hv) ((hinfo A).1.trans (hinfo B).1.symm)
        ((hinfo A).2.trans (hinfo B).2.symm) (pivot A) (number A ⟨0, hL⟩).property he
    · rintro rfl
      rfl
  let row (A : M) (k : Option (Fin r)) : ZMod p :=
    k.elim 1 (Y (pivot A))
  let col (B : M) (S : Finset (Fin L)) (l : Fin L) (k : Option (Fin r)) : ZMod p :=
    k.elim (if l ∈ S then 0 else 1) (fun j => if l ∈ S then X (number B l).val j
      else -X (number B l).val j)
  have hliteral (A B : M) (S : Finset (Fin L)) (l : Fin L) :
      (if l ∈ S then z A B l else 1 - z A B l) =
        ∑ k, row A k * col B S l k := by
    have hcomm : (∑ k, Y (pivot A) k * X (number B l).val k) =
        ∑ k, X (number B l).val k * Y (pivot A) k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [Fintype.sum_option]
    by_cases h : l ∈ S
    · simp only [row, col, Option.elim, if_pos h, mul_zero, zero_add, z, dotProduct]
      exact hcomm.symm
    · simp only [row, col, Option.elim, if_neg h, one_mul, mul_neg, Finset.sum_neg_distrib,
        sub_eq_add_neg, z, dotProduct, hcomm]
  let T := Fin L → Option (Fin r)
  -- The weight label needs only the values `0, …, L`.
  let J := Fin (L + 1) × T
  let P : Matrix M J (ZMod p) := fun A k =>
    (if k.1.val = weight A then 1 else 0) * ∏ l, row A (k.2 l)
  let Q : Matrix J M (ZMod p) := fun k B =>
    ∑ S : Finset (Fin L) with S.card = k.1.val, ∏ l, col B S l (k.2 l)
  have hPQ : P * Q = 1 := by
    ext A B
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    change (∑ d : Fin (L + 1), ∑ t : T, (if d.val = weight A then 1 else 0) *
      (∏ l, row A (t l)) * (∑ S : Finset (Fin L) with S.card = d.val,
        ∏ l, col B S l (t l))) = _
    have hWA : weight A < L + 1 := by
      have h := (A.val.card_filter_le fun j => U j ⬝ᵥ V (pivot A) = β).trans_eq (hinfo A).1
      exact Nat.lt_succ_of_le h
    let w : Fin (L + 1) := ⟨weight A, hWA⟩
    rw [Finset.sum_eq_single w]
    · simp only [w, if_true, one_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ S : Finset (Fin L) with S.card = weight A,
            ∏ l, (if l ∈ S then z A B l else 1 - z A B l) := by
          apply Finset.sum_congr rfl
          intro S _
          simp only [hliteral, Fintype.prod_sum, Finset.prod_mul_distrib]
          rfl
        _ = _ := by
          simp only [patternProduct _ (hz A B)]
          rw [Finset.sum_ite_eq']
          simp [hweight A B]
    · intro d _ hd
      have hne : d.val ≠ weight A := fun h => hd (Fin.ext h)
      simp [hne]
    · simp
  have hcard : M.card ≤ Fintype.card J := by
    have h := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
    rw [hPQ, Matrix.rank_one, Fintype.card_coe] at h
    exact h
  simp only [J, T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_option] at hcard
  -- There is also a factor of `L + 1` for the exact weight of each row.
  have hbound : L + 1 ≤ 2 ^ L := L.lt_two_pow_self
  exact hcard.trans (by
    calc (L + 1) * (r + 1) ^ L ≤ 2 ^ L * (n + 1) ^ L :=
      Nat.mul_le_mul hbound (Nat.pow_le_pow_left (by omega) L)
    _ = (2 * (n + 1)) ^ L := (mul_pow _ _ _).symm)

private lemma fiberCard_le_fiberMax {m n K L : ℕ} (U : Fin K → Fin n → ZMod m)
    (x : Fin n → ZMod m) : (fiber U L x).card ≤ fiberMax U L := by
  classical
  by_cases h : (fiber U L x).Nonempty
  · obtain ⟨A, hA⟩ := h
    change A ∈ (powersetCard L univ).filter _ at hA
    obtain ⟨hA, hx⟩ := Finset.mem_filter.mp hA
    rw [← hx]
    exact Finset.le_sup (f := fun B => (fiber U L (∑ i ∈ B, U i)).card) hA
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma fiberStep {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) (s : ℕ) :
    fiberMax U (s + 1) ≤ (s + 1) * (2 * (n + 1)) ^ (s + 1) * fiberMax U s := by
  classical
  have bound (x : Fin n → ZMod m) :
      matchingNumber (fiber U (s + 1) x) ≤ (2 * (n + 1)) ^ (s + 1) := by
    unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    obtain ⟨hMF, hd⟩ := Finset.mem_filter.mp hM
    exact disjointFiberCard hstr U V hfam hoff (Nat.succ_pos s) x M
      (Finset.mem_powerset.mp hMF) hd
  unfold fiberMax
  apply Finset.sup_le
  intro A _
  let x := ∑ i ∈ A, U i
  let F := fiber U (s + 1) x
  change F.card ≤ _
  have hF (B : Finset (Fin K)) (hB : B ∈ F) : B.card = s + 1 := by
    simpa [F, fiber] using (Finset.mem_filter.mp hB).1
  exact (hypergraph_count (Nat.succ_pos s) F hF).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (bound x)) (degree_le_fiberMax (Nat.succ_pos s) U x))

/-- Iteration from the singleton fiber suffices with the uniform bound on disjoint fibers. -/
private lemma fiberBound {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) (L : ℕ) :
    fiberMax U L ≤ L ^ L * (2 * (n + 1)) ^ (L ^ 2) := by
  induction L with
  | zero =>
    have hz : fiberMax U 0 ≤ 1 := by
      unfold fiberMax
      apply Finset.sup_le
      intro A _
      exact (Finset.card_filter_le _ _).trans (by simp)
    simpa using hz
  | succ s ih =>
    have hpow : s ^ s * (s + 1) ≤ (s + 1) ^ (s + 1) := by
      rw [pow_succ (s + 1) s]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ s) s)
    calc
      fiberMax U (s + 1) ≤ (s + 1) * (2 * (n + 1)) ^ (s + 1) * fiberMax U s :=
        fiberStep hstr U V hfam hoff s
      _ ≤ (s + 1) * (2 * (n + 1)) ^ (s + 1) * (s ^ s * (2 * (n + 1)) ^ (s ^ 2)) :=
        Nat.mul_le_mul_left _ ih
      _ = (s ^ s * (s + 1)) * (2 * (n + 1)) ^ (s ^ 2 + (s + 1)) := by rw [pow_add]; ring
      _ ≤ (s + 1) ^ (s + 1) * (2 * (n + 1)) ^ ((s + 1) ^ 2) := by
        apply Nat.mul_le_mul hpow
        apply Nat.pow_le_pow_right (by omega)
        nlinarith

private lemma chooseLower {K L : ℕ} (h : L ≤ K) : K ^ L ≤ L ^ L * K.choose L := by
  have hprod :
      (∏ i ∈ range L, K * (L - i)) ≤ ∏ i ∈ range L, L * (K - i) := by
    apply Finset.prod_le_prod' _
    intro i hi
    have hiL := (Finset.mem_range.mp hi).le
    have hd := Nat.zero_le (i * (K - L))
    zify [hiL, hiL.trans h, h] at ⊢ hd
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range L L, ← Nat.descFactorial_eq_prod_range K L,
    Nat.descFactorial_eq_factorial_mul_choose L L, Nat.descFactorial_eq_factorial_mul_choose K L,
    Nat.choose_self, mul_one] at hprod
  have hprod' : L.factorial * K ^ L ≤ L.factorial * (L ^ L * K.choose L) := by
    simpa only [mul_comm (L.factorial) (K ^ L), mul_left_comm (L ^ L) (L.factorial)] using hprod
  exact Nat.le_of_mul_le_mul_left hprod' (Nat.factorial_pos L)

private lemma massFiber {m n K L : ℕ} (U : Fin K → Fin n → ZMod m) (h : L ≤ K)
    (x : Fin n → ZMod m) :
    sumDist U L h x = ((fiber U L x).card : ENNReal) / (K.choose L : ENNReal) := by
  classical
  rw [sumDist, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFinset_apply, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, div_eq_mul_inv]
  have hsum : (∑ A : Finset (Fin K), if x = ∑ i ∈ A, U i then
        if A ∈ powersetCard L univ then ((K.choose L : ENNReal)⁻¹) else 0 else 0) =
      ∑ A ∈ fiber U L x, ((K.choose L : ENNReal)⁻¹) := by
    have hF : fiber U L x = (univ : Finset (Finset (Fin K))).filter
        (fun A => A ∈ powersetCard L univ ∧ ∑ i ∈ A, U i = x) := by ext; simp [fiber]
    rw [hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hx : (∑ i ∈ A, U i) = x <;> by_cases hA : A ∈ powersetCard L univ <;>
      simp [hx, hA, eq_comm (a := x)]
  calc
    _ = (∑ A : Finset (Fin K), if x = ∑ i ∈ A, U i then
        if A ∈ powersetCard L univ then ((K.choose L : ENNReal)⁻¹) else 0 else 0) := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hAx : x = ∑ i ∈ A, U i <;> simp only [hAx, if_true, if_false]
    _ = _ := by rw [hsum, Finset.sum_const, nsmul_eq_mul]

private lemma pmfSup_pos {T : Type*} (P : PMF T) : 0 < (⨆ x, P x).toReal := by
  have htop : (⨆ x, P x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup_le fun x => P.coe_le_one x)
  obtain ⟨x, hx⟩ := P.support_nonempty
  exact ENNReal.toReal_pos (ne_of_gt ((P.apply_pos_iff x).mpr hx |>.trans_le (le_iSup P x))) htop

private lemma entropy_nonneg {T : Type*} (P : PMF T) : 0 ≤ minEntropy P := by
  unfold minEntropy
  have hle : (⨆ x, P x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (iSup_le fun x => P.coe_le_one x)
  exact neg_nonneg.mpr (Real.log_nonpos (pmfSup_pos P).le hle)

private lemma entropyFiber {m n K L : ℕ} (U : Fin K → Fin n → ZMod m) (h : L ≤ K)
    {B : ℝ} (hB : 0 < B) (hF : (fiberMax U L : ℝ) ≤ B) :
    Real.log (K.choose L) - Real.log B ≤ minEntropy (sumDist U L h) := by
  classical
  let P := sumDist U L h
  have hn : (0 : ℝ) < K.choose L := by exact_mod_cast Nat.choose_pos h
  have hbound (x : Fin n → ZMod m) : (P x).toReal ≤ B / K.choose L := by
    change (sumDist U L h x).toReal ≤ _
    rw [massFiber, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    apply div_le_div_of_nonneg_right _ hn.le
    exact le_trans (by exact_mod_cast fiberCard_le_fiberMax U x) hF
  have hsup : (⨆ x, P x).toReal ≤ B / K.choose L := by
    have hn0 : 0 ≤ B / (K.choose L : ℝ) := (div_pos hB hn).le
    have hp : ∀ x, P x ≤ ENNReal.ofReal (B / K.choose L) := fun x =>
      (ENNReal.le_ofReal_iff_toReal_le (P.apply_ne_top x) hn0).mpr (hbound x)
    simpa [ENNReal.toReal_ofReal hn0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hp)
  have hl := Real.log_le_log (pmfSup_pos P) hsup
  rw [Real.log_div hB.ne' hn.ne'] at hl
  change _ ≤ -(Real.log (⨆ x, P x).toReal)
  linarith

end MatchVec3Entropy

open MatchVec3Entropy in
/-- Corollary 5.3 of Aggarwal and Obremski. -/
theorem solution (m p q a b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n K : ℕ), 1 ≤ n →
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    ResidueStructure m p q a b α β → IsMVFamily U V → OffDiagIn U V α β →
    ∀ (L : ℕ) (hL : L ≤ K), q ≤ L →
      L * Real.log K - C * (L ^ 2 * Real.log n + L * Real.log L) ≤ minEntropy (sumDist U L hL) := by
  classical
  refine ⟨3 + m, by positivity, ?_⟩
  intro n K hn α β U V hstr hfam hoff L hLK hqL
  have hthree : 3 ≤ L := by
    have hp := hstr.p_prime.two_le
    have hpq := hstr.p_lt_q
    omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hKp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  rcases eq_or_lt_of_le hn with rfl | hn'
  · have hm0 : m ≠ 0 := by
      rw [hstr.m_eq]
      exact mul_ne_zero (pow_ne_zero _ hstr.p_prime.ne_zero) (pow_ne_zero _ hstr.q_prime.ne_zero)
    let _ : NeZero m := ⟨hm0⟩
    have hinj : Function.Injective U := by
      intro i j e
      by_contra h
      exact hfam.2 i j h (e ▸ hfam.1 j)
    have hkm : K ≤ m := by
      simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective U hinj
    have hKexp : (K : ℝ) ≤ 2 ^ m := by
      exact_mod_cast hkm.trans m.lt_two_pow_self.le
    have hlogK := Real.log_le_log hKp hKexp
    rw [Real.log_pow] at hlogK
    have hlog2L : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 2 ≤ L by omega))
    have hlogKm : Real.log K ≤ (m : ℝ) * Real.log L :=
      hlogK.trans (mul_le_mul_of_nonneg_left hlog2L (by positivity))
    apply le_trans _ (entropy_nonneg _)
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left hlogKm hLp.le, mul_nonneg hLp.le hlogL]
  · let D : ℝ := 2 * (n + 1)
    have hDp : 0 < D := by dsimp [D]; positivity
    have hB : 0 < (L : ℝ) ^ L * D ^ (L ^ 2) := by positivity
    have hF : (fiberMax U L : ℝ) ≤ (L : ℝ) ^ L * D ^ (L ^ 2) := by
      dsimp [D]
      exact_mod_cast fiberBound hstr U V hfam hoff L
    have hent := entropyFiber U hLK hB hF
    rw [Real.log_mul (pow_ne_zero _ hLp.ne') (pow_ne_zero _ hDp.ne'), Real.log_pow, Real.log_pow,
      Nat.cast_pow] at hent
    have hchoose : (K : ℝ) ^ L ≤ (L : ℝ) ^ L * (K.choose L : ℝ) := by
      exact_mod_cast chooseLower hLK
    have hlogChoose := Real.log_le_log (pow_pos hKp L) hchoose
    have hch : (0 : ℝ) < K.choose L := by exact_mod_cast Nat.choose_pos hLK
    rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hLp.ne') hch.ne', Real.log_pow] at hlogChoose
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hDle : D ≤ (n : ℝ) ^ 3 := by
      have hh : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn1)]
      dsimp [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (show 0 ≤ (n : ℝ) from by positivity),
        mul_nonneg (sub_nonneg.mpr hn2) (show 0 ≤ (n : ℝ) ^ 2 - 1 from by nlinarith)]
    have hDlog := Real.log_le_log hDp hDle
    rw [Real.log_pow] at hDlog
    norm_num at hDlog
    have hDmul := mul_le_mul_of_nonneg_left hDlog (sq_nonneg (L : ℝ))
    have hnterm : 0 ≤ (L : ℝ) ^ 2 * Real.log n + L * Real.log L := by positivity
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) hnterm, mul_nonneg hLp.le hlogL]
