-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:54:08.94002+00:00
-- url     : https://prove2.me/submissions/8b4bbc60-cc93-400c-8b43-9a55c2389af3

import Definitions.hex_4c.hex_76.Def_DetSupportRank_DeterminantSupport_DegreeVarieties

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport

namespace P2M_519b4d05

/-- index type of size `2^t` -/
def Idx : ℕ → Type
  | 0 => Unit
  | t + 1 => Idx t ⊕ Idx t

instance instFintypeIdx : (t : ℕ) → Fintype (Idx t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => @instFintypeSum (Idx t) (Idx t) (instFintypeIdx t) (instFintypeIdx t)

instance instDecEqIdx : (t : ℕ) → DecidableEq (Idx t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t + 1 => @instDecidableEqSum (Idx t) (Idx t) (instDecEqIdx t) (instDecEqIdx t)

variable {S : Type*} [CommRing S]

/-- Koszul-type block matrices `P_t, Q_t` with `Q_t P_t = P_t Q_t = (∑_{k ≤ t} g_k h_k) • 1`. -/
def PQ (g h : ℕ → S) : (t : ℕ) → Matrix (Idx t) (Idx t) S × Matrix (Idx t) (Idx t) S
  | 0 => (g 0 • (1 : Matrix (Idx 0) (Idx 0) S), h 0 • (1 : Matrix (Idx 0) (Idx 0) S))
  | t + 1 =>
    (Matrix.fromBlocks (PQ g h t).1 (-(g (t+1)) • (1 : Matrix (Idx t) (Idx t) S))
        (h (t+1) • (1 : Matrix (Idx t) (Idx t) S)) (PQ g h t).2,
     Matrix.fromBlocks (PQ g h t).2 (g (t+1) • (1 : Matrix (Idx t) (Idx t) S))
        (-(h (t+1)) • (1 : Matrix (Idx t) (Idx t) S)) (PQ g h t).1)

lemma block_step {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι S) (f a b : S)
    (h1 : Q * P = f • (1 : Matrix ι ι S)) (h2 : P * Q = f • (1 : Matrix ι ι S)) :
    Matrix.fromBlocks Q (a • (1 : Matrix ι ι S)) (-b • (1 : Matrix ι ι S)) P *
      Matrix.fromBlocks P (-a • (1 : Matrix ι ι S)) (b • (1 : Matrix ι ι S)) Q =
        (f + a * b) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) S) ∧
    Matrix.fromBlocks P (-a • (1 : Matrix ι ι S)) (b • (1 : Matrix ι ι S)) Q *
      Matrix.fromBlocks Q (a • (1 : Matrix ι ι S)) (-b • (1 : Matrix ι ι S)) P =
        (f + a * b) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) S) := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul]
  simp only [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    smul_zero]
  constructor <;> congr 1 <;> ext i j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] <;> ring

lemma PQ_mul (g h : ℕ → S) : ∀ t : ℕ,
    (PQ g h t).2 * (PQ g h t).1 =
      (∑ k ∈ Finset.range (t+1), g k * h k) • (1 : Matrix (Idx t) (Idx t) S) ∧
    (PQ g h t).1 * (PQ g h t).2 =
      (∑ k ∈ Finset.range (t+1), g k * h k) • (1 : Matrix (Idx t) (Idx t) S) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩ <;>
    simp only [PQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul] <;> rw [mul_comm]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    exact block_step (PQ g h t).1 (PQ g h t).2 _ (g (t+1)) (h (t+1)) h1 h2


lemma det_PQ_dvd (g h : ℕ → S) (t : ℕ) :
    (PQ g h t).1.det ∣ (∑ k ∈ Finset.range (t+1), g k * h k) ^ Fintype.card (Idx t) := by
  have := congrArg Matrix.det (PQ_mul g h t).1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact Dvd.intro_left _ this

/-! ### Homogeneity -/

section Hom
variable {K : Type*} [Field K] {V D : Type*}

lemma hom_zero (p : V → D → ℤ) (u : D → ℤ) : Homogeneous p u (0 : MvPolynomial V K) := by
  intro e he; simp at he

lemma hom_neg {p : V → D → ℤ} {u : D → ℤ} {f : MvPolynomial V K} (hf : Homogeneous p u f) :
    Homogeneous p u (-f) := by
  intro e he; rw [MvPolynomial.support_neg] at he; exact hf e he

lemma hom_congr {p : V → D → ℤ} {u u' : D → ℤ} {f : MvPolynomial V K} (hu : u = u')
    (hf : Homogeneous p u f) : Homogeneous p u' f := hu ▸ hf

lemma hom_smul_one {ι : Type*} [DecidableEq ι] {p : V → D → ℤ} {c : MvPolynomial V K}
    (i j : ι) (u : D → ℤ) (hc : i = j → Homogeneous p u c) :
    Homogeneous p u ((c • (1 : Matrix ι ι (MvPolynomial V K))) i j) := by
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · rw [if_pos hij, smul_eq_mul, mul_one]; exact hc hij
  · rw [if_neg hij, smul_zero]; exact hom_zero p u

end Hom

variable {K : Type*} [Field K] {d m : ℕ}

def ind (T : Finset (Fin d)) : Fin d → ℕ := fun i => if i ∈ T then 1 else 0

def degs (Sf : ℕ → Finset (Fin d)) : (t : ℕ) → (Idx t → Fin d → ℕ) × (Idx t → Fin d → ℕ)
  | 0 => (fun _ => ind (Sf 0), fun _ => 0)
  | t + 1 =>
    (Sum.elim (fun i => (degs Sf t).1 i + 1) (fun i => (degs Sf t).2 i + 1 + ind (Sf (t+1))),
     Sum.elim (fun i => (degs Sf t).2 i + 1) (fun i => (degs Sf t).1 i + ind (Sf (t+1))))

lemma hom_PQ (g h : ℕ → MvPolynomial (Fin d × Fin m) K) (Sf : ℕ → Finset (Fin d))
    (hg : ∀ k, Homogeneous rowWeight (fun u => (ind (Sf k) u : ℤ)) (g k))
    (hh : ∀ k, Homogeneous rowWeight (fun u => 1 - (ind (Sf k) u : ℤ)) (h k)) :
    ∀ t (i j : Idx t),
      Homogeneous rowWeight (fun u => ((degs Sf t).1 j u : ℤ) - ((degs Sf t).2 i u : ℤ))
        ((PQ g h t).1 i j) ∧
      Homogeneous rowWeight (fun u => ((degs Sf t).2 j u : ℤ) - ((degs Sf t).1 i u : ℤ) + 1)
        ((PQ g h t).2 i j) := by
  intro t
  induction t with
  | zero =>
    intro i j
    constructor
    · refine hom_smul_one i j _ fun _ => hom_congr ?_ (hg 0)
      funext u; simp [degs]
    · refine hom_smul_one i j _ fun _ => hom_congr ?_ (hh 0)
      funext u; simp [degs] <;> ring
  | succ t ih =>
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · constructor
      · refine hom_congr ?_ (ih i j).1
        funext u; simp [degs]
      · refine hom_congr ?_ (ih i j).2
        funext u; simp [degs]
    · constructor
      · refine hom_smul_one i j _ fun hij => hom_neg (hom_congr ?_ (hg (t+1)))
        subst hij; funext u; simp [degs] <;> ring
      · refine hom_smul_one i j _ fun hij => hom_congr ?_ (hg (t+1))
        subst hij; funext u; simp [degs] <;> ring
    · constructor
      · refine hom_smul_one i j _ fun hij => hom_congr ?_ (hh (t+1))
        subst hij; funext u; simp [degs] <;> ring
      · refine hom_smul_one i j _ fun hij => hom_neg (hom_congr ?_ (hh (t+1)))
        subst hij; funext u; simp [degs] <;> ring
    · constructor
      · refine hom_congr ?_ (ih i j).2
        funext u; simp [degs] <;> ring
      · refine hom_congr ?_ (ih i j).1
        funext u; simp [degs] <;> ring


/-! ### Power sums -/

lemma degreeDot_add (a b : Fin d → ℕ) (y : Fin d → ℂ) :
    degreeDot (a + b) y = degreeDot a y + degreeDot b y := by
  simp only [degreeDot, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma degreeDot_one (y : Fin d → ℂ) : degreeDot (1 : Fin d → ℕ) y = ∑ i, y i := by
  simp [degreeDot]

lemma degreeDot_zero (y : Fin d → ℂ) : degreeDot (0 : Fin d → ℕ) y = 0 := by
  simp [degreeDot]

lemma degreeDot_ind (T : Finset (Fin d)) (y : Fin d → ℂ) :
    degreeDot (ind T) y = ∑ i ∈ T, y i := by
  simp [degreeDot, ind, Finset.sum_ite_mem]

lemma power_step {ι : Type*} [Fintype ι] (A B : ι → ℂ) (s : ℂ) (j : ℕ) :
    (∑ x : ι ⊕ ι, (Sum.elim A (fun i => B i + s) x) ^ j) -
      (∑ x : ι ⊕ ι, (Sum.elim B (fun i => A i + s) x) ^ j) =
    -∑ l ∈ Finset.range j, (j.choose l : ℂ) * s ^ (j - l) *
      ((∑ i, A i ^ l) - ∑ i, B i ^ l) := by
  have key : ∀ C : ι → ℂ, ∑ i, (C i + s) ^ j =
      ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * s ^ (j - l) * ∑ i, C i ^ l := by
    intro C
    simp only [add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [key A, key B, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

lemma sum_Idx_succ (t : ℕ) (F : Idx (t+1) → ℂ) :
    ∑ x : Idx (t+1), F x = ∑ i : Idx t, F (Sum.inl i) + ∑ i : Idx t, F (Sum.inr i) :=
  Fintype.sum_sum_type F

lemma power_main (Sf : ℕ → Finset (Fin d)) (y : Fin d → ℂ) (hσ : ∑ i, y i = 0) :
    ∀ t : ℕ, (∀ j ≤ t, (∑ i : Idx t, degreeDot ((degs Sf t).1 i) y ^ j) -
        ∑ i : Idx t, degreeDot ((degs Sf t).2 i) y ^ j = 0) ∧
      (∑ i : Idx t, degreeDot ((degs Sf t).1 i) y ^ (t + 1)) -
        ∑ i : Idx t, degreeDot ((degs Sf t).2 i) y ^ (t + 1) =
        (-1) ^ t * ((t + 1).factorial : ℂ) *
          ∏ k ∈ Finset.range (t + 1), degreeDot (ind (Sf k)) y := by
  intro t
  induction t with
  | zero =>
    constructor
    · intro j hj
      have : j = 0 := by omega
      subst this
      simp
    · simp only [degs, pow_one, zero_add, Finset.prod_range_one, pow_zero, Nat.factorial_one,
        Nat.cast_one, one_mul, degreeDot_zero, Finset.sum_const_zero, sub_zero]
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Idx 0) = 1 from rfl, one_smul]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hA : ∀ i : Idx t, degreeDot ((degs Sf (t+1)).1 (Sum.inl i)) y =
        degreeDot ((degs Sf t).1 i) y := by
      intro i; simp [degs, degreeDot_add, degreeDot_one, hσ]
    have hA' : ∀ i : Idx t, degreeDot ((degs Sf (t+1)).1 (Sum.inr i)) y =
        degreeDot ((degs Sf t).2 i) y + degreeDot (ind (Sf (t+1))) y := by
      intro i; simp [degs, degreeDot_add, degreeDot_one, hσ]
    have hB : ∀ i : Idx t, degreeDot ((degs Sf (t+1)).2 (Sum.inl i)) y =
        degreeDot ((degs Sf t).2 i) y := by
      intro i; simp [degs, degreeDot_add, degreeDot_one, hσ]
    have hB' : ∀ i : Idx t, degreeDot ((degs Sf (t+1)).2 (Sum.inr i)) y =
        degreeDot ((degs Sf t).1 i) y + degreeDot (ind (Sf (t+1))) y := by
      intro i; simp [degs, degreeDot_add, degreeDot_one, hσ]
    have hstep : ∀ j, (∑ i : Idx (t+1), degreeDot ((degs Sf (t+1)).1 i) y ^ j) -
        ∑ i : Idx (t+1), degreeDot ((degs Sf (t+1)).2 i) y ^ j =
        -∑ l ∈ Finset.range j, (j.choose l : ℂ) * degreeDot (ind (Sf (t+1))) y ^ (j - l) *
          ((∑ i : Idx t, degreeDot ((degs Sf t).1 i) y ^ l) -
            ∑ i : Idx t, degreeDot ((degs Sf t).2 i) y ^ l) := by
      intro j
      rw [sum_Idx_succ, sum_Idx_succ]
      simp only [hA, hA', hB, hB']
      have := power_step (fun i : Idx t => degreeDot ((degs Sf t).1 i) y)
        (fun i : Idx t => degreeDot ((degs Sf t).2 i) y) (degreeDot (ind (Sf (t+1))) y) j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
      rw [← this]
    constructor
    · intro j hj
      rw [hstep j, neg_eq_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [ih1 l (by omega), mul_zero]
    · rw [hstep (t + 1 + 1), Finset.sum_range_succ]
      rw [Finset.sum_eq_zero (fun l hl => by
        rw [Finset.mem_range] at hl
        rw [ih1 l (by omega), mul_zero])]
      rw [ih2, Nat.choose_succ_self_right, show t + 1 + 1 - (t + 1) = 1 by omega, pow_one,
        Finset.prod_range_succ (n := t + 1), Nat.factorial_succ (t + 1)]
      push_cast
      ring


lemma hom_of_sml {inst : DecidableEq (Fin d)} {T : Finset (Fin d)}
    {f : MvPolynomial (Fin d × Fin m) K}
    (hf : @SetMultCost.IsSetMultilinearOn (Fin d × Fin m) (Fin d) K _ inst Prod.fst T f) :
    Homogeneous rowWeight (fun u => (ind T u : ℤ)) f := by
  intro e he
  funext u
  have h1 := hf e he u
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
  simp only [Finsupp.sum, Nat.cast_sum] at h2
  simp only [monomialDegree, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, rowWeight,
    smul_eq_mul, ind]
  convert h2 using 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp_all
  · split_ifs <;> simp_all


theorem main_cover (f : MvPolynomial (Fin d × Fin m) K) {inst : DecidableEq (Fin d)}
    (hml : @SetMultCost.IsSetMultilinearOn (Fin d × Fin m) (Fin d) K _ inst Prod.fst
      Finset.univ f)
    (r : ℕ) (hr : HasPartitionDecomposition f r) (hr1 : 1 ≤ r) :
    ∃ S : Fin r → Finset (Fin d), (∀ i, (S i).Nonempty ∧ S i ≠ Finset.univ) ∧
      degreeVariety f r ⊆ {y | ∃ i, y ∈ subsetHyperplane (S i)} := by
  obtain ⟨S, g, h, hS, hfgh⟩ := hr
  refine ⟨S, fun i => ⟨(hS i).1, (hS i).2.1⟩, ?_⟩
  intro y hy
  have hσ : ∑ i, y i = 0 := by
    have hrel : DegreeRelation f (fun (_ : Fin 1) (_ : Fin d) => (1 : ℕ))
        (fun (_ : Fin 1) (_ : Fin d) => (0 : ℕ)) := by
      refine ⟨Equiv.refl _, (Matrix.of fun _ _ => f : Matrix (Fin 1) (Fin 1) _), ?_, 1, ?_⟩
      · intro i j
        refine hom_congr ?_ (hom_of_sml hml)
        funext u; simp [ind]
      · rw [Matrix.det_fin_one, pow_one, Matrix.of_apply]
    have := hy 1 _ _ hrel
    simp only [Fin.sum_univ_one, degreeDot, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero] at this
    rw [zero_pow (by omega)] at this
    exact (pow_eq_zero_iff (by omega)).mp this
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  let g' : ℕ → MvPolynomial (Fin d × Fin m) K := fun k => if hk : k < t + 1 then g ⟨k, hk⟩ else 0
  let h' : ℕ → MvPolynomial (Fin d × Fin m) K := fun k => if hk : k < t + 1 then h ⟨k, hk⟩ else 0
  let Sf : ℕ → Finset (Fin d) := fun k => if hk : k < t + 1 then S ⟨k, hk⟩ else ∅
  have hg' : ∀ k, Homogeneous rowWeight (fun u => (ind (Sf k) u : ℤ)) (g' k) := by
    intro k
    by_cases hk : k < t + 1
    · simp only [g', Sf, dif_pos hk]; exact hom_of_sml (hS ⟨k, hk⟩).2.2.1
    · simp only [g', dif_neg hk]; exact hom_zero _ _
  have hh' : ∀ k, Homogeneous rowWeight (fun u => 1 - (ind (Sf k) u : ℤ)) (h' k) := by
    intro k
    by_cases hk : k < t + 1
    · simp only [h', Sf, dif_pos hk]
      refine hom_congr ?_ (hom_of_sml (hS ⟨k, hk⟩).2.2.2)
      funext u; simp only [ind, Finset.mem_sdiff, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
    · simp only [h', dif_neg hk]; exact hom_zero _ _
  have hsum : ∑ k ∈ Finset.range (t + 1), g' k * h' k = f := by
    rw [hfgh, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g', h', dif_pos k.isLt, Fin.eta]
  have hrel : DegreeRelation f (fun i => (degs Sf t).1 ((Fintype.equivFin (Idx t)).symm i))
      (fun i => (degs Sf t).2 ((Fintype.equivFin (Idx t)).symm i)) := by
    refine ⟨Equiv.refl _, (PQ g' h' t).1.submatrix (Fintype.equivFin (Idx t)).symm
      (Fintype.equivFin (Idx t)).symm, ?_, Fintype.card (Idx t), ?_⟩
    · intro i j
      exact (hom_PQ g' h' Sf hg' hh' t _ _).1
    · rw [Matrix.det_submatrix_equiv_self, ← hsum]
      exact det_PQ_dvd g' h' t
  have h1 := hy _ _ _ hrel
  rw [Equiv.sum_comp (Fintype.equivFin (Idx t)).symm
      (fun x => degreeDot ((degs Sf t).1 x) y ^ (t+1)),
    Equiv.sum_comp (Fintype.equivFin (Idx t)).symm
      (fun x => degreeDot ((degs Sf t).2 x) y ^ (t+1))] at h1
  have h2 := (power_main Sf y hσ t).2
  rw [h1, sub_self] at h2
  have h3 : ∏ k ∈ Finset.range (t + 1), degreeDot (ind (Sf k)) y = 0 := by
    have hne : ((-1 : ℂ) ^ t * ((t + 1).factorial : ℂ)) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      exact_mod_cast (Nat.factorial_pos _).ne'
    exact (mul_eq_zero.mp h2.symm).resolve_left hne
  obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp h3
  rw [Finset.mem_range] at hk
  refine ⟨⟨k, hk⟩, ?_⟩
  show ∑ i ∈ S ⟨k, hk⟩, y i = 0
  rw [degreeDot_ind] at hk0
  simp only [Sf, dif_pos hk] at hk0
  exact hk0

end P2M_519b4d05

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {K : Type*} [Field K] {d m : ℕ}
    (hd : 2 ≤ d) (hm : 0 < m) (f : MvPolynomial (Fin d × Fin m) K)
    (hf : f ≠ 0) (hml : SetMultCost.IsSetMultilinearOn Prod.fst Finset.univ f) :
    coveringRank f ≤ partitionRank f := by
  unfold partitionRank
  refine le_iInf fun r => ?_
  obtain ⟨r, hr⟩ := r
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      obtain ⟨S, g, h, _, hfgh⟩ := hr
      exact absurd (by simpa using hfgh) hf
    · exact h0
  obtain ⟨S, hS, hcov⟩ := P2M_519b4d05.main_cover f hml r hr hr1
  unfold coveringRank
  exact iInf_le_of_le ⟨r, hr1, S, hS, hcov⟩ le_rfl
