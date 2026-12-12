-- Prove2me | solution 1 for SmoothVDCP.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:08.515538+00:00
-- url     : https://prove2.me/submissions/1add07fe-62f3-4aa4-91c7-27ee3b45041a

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

namespace Sol49

open Polynomial

/-- binomial polynomial `X(X-1)...(X-j+1)/j!` -/
noncomputable def P (p : ℕ) (j : ℕ) : (ZMod p)[X] :=
  C ((j.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) j

lemma factorial_ne_zero {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (j.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  omega

lemma binom_eq_eval {p : ℕ} [Fact p.Prime] (x : ZMod p) {j : ℕ} (hj : j < p) :
    binom x j = (P p j).eval x := by
  have hx : x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [P, eval_mul, eval_C, hx, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (factorial_ne_zero hj), one_mul, binom, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ZMod.val_lt x)]

lemma natDegree_P {p : ℕ} [Fact p.Prime] (j : ℕ) : (P p j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree (ZMod p) j).le

lemma coeff_P {p : ℕ} [Fact p.Prime] (j : ℕ) : (P p j).coeff j = (j.factorial : ZMod p)⁻¹ := by
  rw [P, coeff_C_mul]
  have := (monic_descPochhammer (ZMod p) j).coeff_natDegree
  rw [descPochhammer_natDegree] at this
  rw [this, mul_one]

lemma comp_linear_coeff {p : ℕ} (Q q : (ZMod p)[X]) (n : ℕ) (hQ : Q.natDegree ≤ n)
    (hq : q.natDegree ≤ 1) (N : ℕ) (hN : n ≤ N) :
    (Q.comp q).coeff N = if N = n then Q.coeff n * q.coeff 1 ^ n else 0 := by
  have hdeg : (Q.comp q).natDegree ≤ n :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hQ hq).trans (by simp))
  split_ifs with h
  · subst h
    rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
    by_cases hn : N ∈ Q.support
    · rw [Finset.sum_eq_single N]
      · rw [coeff_C_mul]
        congr 1
        have := coeff_pow_of_natDegree_le (m := N) hq
        rwa [mul_one] at this
      · intro e he hne
        have hle : e ≤ N := (le_natDegree_of_mem_supp e he).trans hQ
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := q ^ e), mul_zero]
        exact (natDegree_pow_le.trans (Nat.mul_le_mul_left e hq)).trans_lt (by omega)
      · intro h; exact absurd hn h
    · rw [notMem_support_iff.mp hn, zero_mul]
      refine Finset.sum_eq_zero fun e he => ?_
      have hle : e ≤ N := (le_natDegree_of_mem_supp e he).trans hQ
      have hne : e ≠ N := fun h => hn (h ▸ he)
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := q ^ e), mul_zero]
      exact (natDegree_pow_le.trans (Nat.mul_le_mul_left e hq)).trans_lt (by omega)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma lin_natDegree {p : ℕ} (z u : ZMod p) : (C z + X * C u).natDegree ≤ 1 := by
  rw [add_comm, X_mul_C]; exact natDegree_linear_le

lemma lin_coeff {p : ℕ} (z u : ZMod p) : (C z + X * C u).coeff 1 = u := by
  simp [coeff_C]

lemma lin_eval {p : ℕ} (z u t : ZMod p) : (C z + X * C u).eval t = z + t * u := by
  simp only [eval_add, eval_C, eval_mul, eval_X]


open scoped fwdDiff in
lemma binomCoeff_eq_fwdDiff {p : ℕ} (g : ZMod p → ZMod p) (m : ℕ) :
    binomCoeff g m = (fwdDiff (1 : ZMod p))^[m] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift, binomCoeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [zsmul_eq_mul, smul_eq_mul]

open scoped fwdDiff in
lemma newton {p : ℕ} [Fact p.Prime] (Q : (ZMod p)[X]) (D : ℕ) (hQ : Q.natDegree < D)
    (t : ZMod p) :
    Q.eval t = ∑ k ∈ Finset.range D, binom t k * binomCoeff Q.eval k := by
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ZMod p) Q.eval t.val 0
  rw [zero_add, nsmul_one, ZMod.natCast_zmod_val] at h1
  rw [h1]
  simp only [binom, binomCoeff_eq_fwdDiff, nsmul_eq_mul]
  have hz : ∀ k, D ≤ k → (fwdDiff (1 : ZMod p))^[k] Q.eval 0 = 0 := fun k hk => by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  rw [Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right (t.val+1) D)),
    Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left D (t.val+1)))]
  · intro k hk hk'; simp at hk hk'; rw [hz k hk', mul_zero]
  · intro k hk hk'; simp at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]


lemma binomCoeff_binom {p : ℕ} [Fact p.Prime] (k n : ℕ) (hn : n < p) :
    binomCoeff (fun t : ZMod p => binom t k) n = if n = k then 1 else 0 := by
  have h := fwdDiff_iter_choose_zero k n
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h2 := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h2
  rw [binomCoeff, ← h2]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < p := by simp at hx; omega
  simp only [binom, ZMod.val_natCast, Nat.mod_eq_of_lt hx', smul_eq_mul, zero_add, mul_one]
  push_cast; ring

lemma binomCoeff_add {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g₁ g₂ : ZMod p → M) (n : ℕ) :
    binomCoeff (g₁ + g₂) n = binomCoeff g₁ n + binomCoeff g₂ n := by
  simp [binomCoeff, smul_add, Finset.sum_add_distrib]

lemma binomCoeff_lin {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (c e : ℕ → ZMod p) (n : ℕ)
    (hn : n < p) (hn0 : n ≠ 0) :
    binomCoeff (fun y : ZMod p => ∑ j ∈ S, (binom y j - e j) * c j) n =
      ∑ j ∈ S, if n = j then c j else 0 := by
  have hF1 : ∀ j, ∑ x ∈ Finset.range (n + 1),
      (-1 : ZMod p) ^ (n - x) * (n.choose x : ZMod p) * binom (x : ZMod p) j =
      if n = j then 1 else 0 := by
    intro j
    have := binomCoeff_binom j n hn
    simpa [binomCoeff, smul_eq_mul] using this
  have hF0 : ∑ x ∈ Finset.range (n + 1), (-1 : ZMod p) ^ (n - x) * (n.choose x : ZMod p) = 0 := by
    have := hF1 0
    simpa [binom, if_neg hn0] using this
  simp only [binomCoeff, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∑ x ∈ Finset.range (n + 1), (-1 : ZMod p) ^ (n - x) * (n.choose x : ZMod p) *
      ((binom (x : ZMod p) j - e j) * c j) =
      (∑ x ∈ Finset.range (n + 1), (-1 : ZMod p) ^ (n - x) * (n.choose x : ZMod p) *
        binom (x : ZMod p) j) * c j -
      e j * c j * ∑ x ∈ Finset.range (n + 1), (-1 : ZMod p) ^ (n - x) * (n.choose x : ZMod p) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [e1, hF1, hF0]
  split_ifs <;> ring

lemma map_uniform_of_translate {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [AddGroup α] [AddGroup β] (F : α → β) (hF : ∀ δ : β, ∃ w : α, ∀ x, F (x + w) = F x + δ) :
    PMF.map F (PMF.uniformOfFintype α) = PMF.uniformOfFintype β := by
  have key : ∀ y δ, PMF.map F (PMF.uniformOfFintype α) (y + δ) =
      PMF.map F (PMF.uniformOfFintype α) y := by
    intro y δ
    obtain ⟨w, hw⟩ := hF δ
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← Equiv.sum_comp (Equiv.addRight w)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (y + δ = F (Equiv.addRight w x)) ↔ (y = F x) := by
      rw [Equiv.coe_addRight, hw, add_left_inj]
    classical
    exact if_congr this rfl rfl
  have hc : ∀ y, PMF.map F (PMF.uniformOfFintype α) y = PMF.map F (PMF.uniformOfFintype α) 0 :=
    fun y => by simpa using key 0 y
  ext y
  rw [hc y, PMF.uniformOfFintype_apply]
  have hsum := PMF.tsum_coe (PMF.map F (PMF.uniformOfFintype α))
  rw [tsum_fintype, Finset.sum_congr rfl (fun y _ => hc y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

theorem main (p : ℕ) [Fact p.Prime] (r ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (top : Fin ℓ → Fin r → ZMod p) (u z : Fin ℓ → ZMod p) (hu : u ≠ 0)
    (_h6 : ∑ i, (u i) ^ d • top i = 0) :
    let coeff : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → Fin ℓ → ℕ → Fin r → ZMod p :=
      fun low i j => if h : 1 ≤ j ∧ j < d then low i ⟨j - 1, by omega⟩ else if j = d then top i else 0
    let G : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → ZMod p → Fin r → ZMod p :=
      fun low t => ∑ i, ∑ j ∈ Finset.Icc 1 d, (binom (z i + t * u i) j - binom (z i) j) • coeff low i j
    PMF.map (fun low => fun k : Fin (d - 1) => binomCoeff (G low) (k.val + 1))
        (PMF.uniformOfFintype (Fin ℓ → Fin (d - 1) → Fin r → ZMod p)) =
      PMF.uniformOfFintype (Fin (d - 1) → Fin r → ZMod p) := by
  intro coeff G
  let cl : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → Fin ℓ → ℕ → Fin r → ZMod p :=
    fun w i j => if h : 1 ≤ j ∧ j < d then w i ⟨j - 1, by omega⟩ else 0
  have hcoeff : ∀ low w i j, coeff (low + w) i j = coeff low i j + cl w i j := by
    intro low w i j; simp only [coeff, cl]; split_ifs <;> simp
  have hcl_add : ∀ a b i j, cl (a + b) i j = cl a i j + cl b i j := by
    intro a b i j; simp only [cl]; split_ifs <;> simp
  let Glin : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → ZMod p → Fin r → ZMod p :=
    fun w t => ∑ i, ∑ j ∈ Finset.Icc 1 d, (binom (z i + t * u i) j - binom (z i) j) • cl w i j
  have hG : ∀ low w, G (low + w) = G low + Glin w := by
    intro low w; funext t
    simp only [G, Glin, hcoeff, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  have hGlin_add : ∀ a b, Glin (a + b) = Glin a + Glin b := by
    intro a b; funext t
    simp only [Glin, hcl_add, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  let Λ : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → Fin (d - 1) → Fin r → ZMod p :=
    fun w k => binomCoeff (Glin w) (k.val + 1)
  have hΛadd : ∀ a b, Λ (a + b) = Λ a + Λ b := by
    intro a b; funext k
    simp only [Λ, hGlin_add, binomCoeff_add, Pi.add_apply]
  have hsurj : ∀ δ, ∃ w, Λ w = δ := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hu
    have hvanish : ∀ w, Λ w = 0 → ∀ m t, Glin w t m = 0 := by
      intro w hw m t
      let Q : (ZMod p)[X] := ∑ i, ∑ j ∈ Finset.Icc 1 d,
        ((P p j).comp (C (z i) + X * C (u i)) - C ((P p j).eval (z i))) * C (cl w i j m)
      have hdp' : ∀ j ∈ Finset.Icc 1 d, j < p := fun j hj => by simp at hj; omega
      have hQeval : ∀ s, Q.eval s = Glin w s m := by
        intro s
        simp only [Q, Glin, eval_finsetSum, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, eval_mul, eval_sub, eval_comp, eval_C, lin_eval]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [binom_eq_eval _ (hdp' j hj), binom_eq_eval _ (hdp' j hj)]
      have hQdeg : Q.natDegree < d := by
        have : Q.natDegree ≤ d - 1 := by
          refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
            natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          by_cases hjd : j < d
          · refine (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
            rw [natDegree_C, max_le_iff]
            refine ⟨natDegree_comp_le.trans ?_, Nat.zero_le _⟩
            have := Nat.mul_le_mul (natDegree_P (p := p) j) (lin_natDegree (z i) (u i))
            omega
          · have : cl w i j m = 0 := by simp only [cl]; rw [dif_neg (by omega)]; rfl
            rw [this, C_0, mul_zero, natDegree_zero]; exact Nat.zero_le _
        omega
      have hfun : Q.eval = fun s => Glin w s m := funext hQeval
      rw [← hQeval, newton Q d hQdeg t, hfun]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hc : binomCoeff (fun s => Glin w s m) k = binomCoeff (Glin w) k m := by
        simp [binomCoeff, Finset.sum_apply]
      rw [hc]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [binomCoeff, Glin]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have := congrFun (congrFun hw ⟨k', by simp at hk; omega⟩) m
        simp only [Λ, Pi.zero_apply] at this
        rw [this, mul_zero]
    let φ : (Fin (d - 1) → Fin r → ZMod p) →+ (Fin (d - 1) → Fin r → ZMod p) :=
      AddMonoidHom.mk' (fun w' => Λ (Pi.single i0 w')) (fun a b => by
        simp only [Pi.single_add]; exact hΛadd _ _)
    have hinj : Function.Injective φ := by
      refine (injective_iff_map_eq_zero φ).2 fun w' hw' => ?_
      have hw0 : Λ (Pi.single i0 w') = 0 := hw'
      have hv := hvanish _ hw0
      funext k m
      let c : ℕ → ZMod p := fun j => cl (Pi.single i0 w') i0 j m
      let ρ : ZMod p → ZMod p := fun y =>
        ∑ j ∈ Finset.Icc 1 d, (binom y j - binom (z i0) j) * c j
      have hρ : ∀ y, ρ y = 0 := by
        intro y
        have h1 := hv m ((y - z i0) / u i0)
        have h2 : z i0 + (y - z i0) / u i0 * u i0 = y := by
          rw [div_mul_cancel₀ _ hi0]; ring
        simp only [Glin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [Finset.sum_eq_single i0] at h1
        · rw [h2] at h1; exact h1
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [cl, Pi.single_eq_of_ne hi]; split_ifs <;> simp
        · simp
      have hρ0 : binomCoeff ρ (k.val + 1) = 0 := by
        have : ρ = fun _ => 0 := funext hρ
        rw [this]; simp [binomCoeff]
      have e : binomCoeff ρ (k.val + 1) = ∑ j ∈ Finset.Icc 1 d, if k.val + 1 = j then c j else 0 :=
        binomCoeff_lin _ c (fun j => binom (z i0) j) _ (by have := k.isLt; omega) (by omega)
      rw [e, Finset.sum_ite_eq, if_pos (by simp; have := k.isLt; omega)] at hρ0
      simp only [c, cl] at hρ0
      rw [dif_pos ⟨by omega, by have := k.isLt; omega⟩] at hρ0
      simpa using hρ0
    intro δ
    obtain ⟨w', hw'⟩ := (Finite.injective_iff_surjective.1 hinj) δ
    exact ⟨Pi.single i0 w', hw'⟩
  apply map_uniform_of_translate
  intro δ
  obtain ⟨w, hw⟩ := hsurj δ
  subst hw
  refine ⟨w, fun low => ?_⟩
  funext k
  simp only [hG, binomCoeff_add, Pi.add_apply, Λ]

end Sol49

theorem solution (p : ℕ) [Fact p.Prime] (r ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (top : Fin ℓ → Fin r → ZMod p) (u z : Fin ℓ → ZMod p) (hu : u ≠ 0)
    (h6 : ∑ i, (u i) ^ d • top i = 0) :
    let coeff : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → Fin ℓ → ℕ → Fin r → ZMod p :=
      fun low i j => if h : 1 ≤ j ∧ j < d then low i ⟨j - 1, by omega⟩ else if j = d then top i else 0
    let G : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → ZMod p → Fin r → ZMod p :=
      fun low t => ∑ i, ∑ j ∈ Finset.Icc 1 d, (binom (z i + t * u i) j - binom (z i) j) • coeff low i j
    PMF.map (fun low => fun k : Fin (d - 1) => binomCoeff (G low) (k.val + 1))
        (PMF.uniformOfFintype (Fin ℓ → Fin (d - 1) → Fin r → ZMod p)) =
      PMF.uniformOfFintype (Fin (d - 1) → Fin r → ZMod p) :=
  Sol49.main p r ℓ d hd1 hdp top u z hu h6
