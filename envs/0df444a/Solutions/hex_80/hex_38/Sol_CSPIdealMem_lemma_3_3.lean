-- Prove2me | solution 1 for CSPIdealMem.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:49:49.707755+00:00
-- url     : https://prove2.me/submissions/ed4384c8-af85-4b5e-b4ca-1e02fad60024

import Mathlib
import Definitions.hex_1e.hex_1e.Def_CSPIdealMem_Indicator

open CSPIdealMem

namespace P2M_8038ddb9

/-- Rotation of the index of a `p`-tuple. -/
def rotPerm (p : ℕ) (γ : Type) : Equiv.Perm (Fin p → γ) where
  toFun v := v ∘ finRotate p
  invFun v := v ∘ (finRotate p).symm
  left_inv v := by funext j; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv v := by funext j; simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma rotPerm_apply (p : ℕ) (γ : Type) (v : Fin p → γ) : rotPerm p γ v = v ∘ finRotate p := rfl

lemma rotPerm_pow_prime {p : ℕ} (hp : p.Prime) (γ : Type) : rotPerm p γ ^ p = 1 := by
  have h2 : 2 ≤ p := hp.two_le
  have hord : orderOf (finRotate p) = p := by
    rw [(isCycle_finRotate_of_le h2).orderOf, support_finRotate_of_le h2, Finset.card_univ,
      Fintype.card_fin]
  have hfp : finRotate p ^ p = 1 := by
    have := pow_orderOf_eq_one (finRotate p)
    rwa [hord] at this
  have key : ∀ k : ℕ, ∀ v : Fin p → γ, (rotPerm p γ ^ k) v = v ∘ ⇑(finRotate p ^ k) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.coe_mul]
      rfl
  exact Equiv.ext fun v => by rw [key, hfp]; rfl

lemma const_of_rot {γ : Type} {p : ℕ} (hp : 0 < p) (v : Fin p → γ) (hv : v ∘ finRotate p = v)
    (j : Fin p) : v j = v ⟨0, hp⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have step : ∀ i : Fin (m + 1), v (i + 1) = v i := fun i => by
    have := congrFun hv i
    simp only [Function.comp_apply, finRotate_apply] at this
    exact this
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, by omega⟩ : Fin (m + 1)) + 1 := by
      ext
      have hlt : (⟨k, by omega⟩ : Fin (m + 1)) < Fin.last m := by
        rw [Fin.lt_def, Fin.val_last]; show k < m; omega
      rw [Fin.val_add_one_of_lt hlt]
    rw [h1, step, ih]

/-- Lemma A: counting rotation-invariant tuples modulo `p`. -/
lemma card_rot_modEq {p : ℕ} (hp : p.Prime) {γ : Type} [Fintype γ] [DecidableEq γ]
    (Q : (Fin p → γ) → Prop) [DecidablePred Q] (hQ : ∀ v, Q (v ∘ finRotate p) ↔ Q v) :
    Fintype.card {v // Q v} ≡ Fintype.card {c : γ // Q (fun _ => c)} [MOD p] := by
  have := Fact.mk hp
  let σ : Equiv.Perm {v // Q v} := (rotPerm p γ).subtypePerm (fun v => hQ v)
  have hσ : σ ^ p ^ 1 = 1 := by
    rw [pow_one]
    have key : ∀ k : ℕ, ∀ v : {v // Q v}, ((σ ^ k) v).1 = (rotPerm p γ ^ k) v.1 := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, Equiv.Perm.mul_apply]
        rfl
    exact Equiv.ext fun v => Subtype.ext (by rw [key, rotPerm_pow_prime hp]; rfl)
  have h1 := Equiv.Perm.card_compl_support_modEq hσ
  have heq : σ.supportᶜ.card = Fintype.card {c : γ // Q (fun _ => c)} := by
    rw [← Fintype.card_coe]
    have hp0 : 0 < p := hp.pos
    refine Fintype.card_congr
      { toFun := fun v => ⟨v.1.1 ⟨0, hp0⟩, ?_⟩
        invFun := fun c => ⟨⟨fun _ => c.1, c.2⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hv := v.2
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at hv
      have hrot : v.1.1 ∘ finRotate p = v.1.1 := congrArg Subtype.val hv
      have hc : v.1.1 = fun _ => v.1.1 ⟨0, hp0⟩ := funext fun j => const_of_rot hp0 _ hrot j
      have := v.1.2
      rw [hc] at this
      exact this
    · rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
      rfl
    · intro v
      have hv := v.2
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at hv
      have hrot : v.1.1 ∘ finRotate p = v.1.1 := congrArg Subtype.val hv
      apply Subtype.ext; apply Subtype.ext
      exact (funext fun j => const_of_rot hp0 _ hrot j).symm
    · intro c
      rfl
  rw [heq] at h1
  exact h1.symm

/-- Lemma B: the weighted version. -/
lemma sum_rot_modEq {p : ℕ} (hp : p.Prime) {β : Type} [Fintype β] [DecidableEq β]
    (Q : (Fin p → β) → Prop) [DecidablePred Q] (hQ : ∀ v, Q (v ∘ finRotate p) ↔ Q v)
    (g : β → ℕ) :
    (∑ a : Fin p → β, if Q a then ∏ j, g (a j) else 0)
      ≡ ∑ c : β, if Q (fun _ => c) then g c else 0 [MOD p] := by
  let γ := Σ c : β, Fin (g c)
  let Q' : (Fin p → γ) → Prop := fun w => Q (fun j => (w j).1)
  have hQ' : ∀ w, Q' (w ∘ finRotate p) ↔ Q' w := fun w => hQ (fun j => (w j).1)
  have hA := card_rot_modEq hp Q' hQ'
  have hfib : ∀ b : β, Fintype.card {c : γ // c.1 = b} = g b := fun b => by
    rw [Fintype.card_congr (Equiv.sigmaSubtype b), Fintype.card_fin]
  have h1 : Fintype.card {w // Q' w} = ∑ a : Fin p → β, if Q a then ∏ j, g (a j) else 0 := by
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin p → γ => fun j => (w j).1)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with hQa
    · have hcard : Fintype.card ((j : Fin p) → {c : γ // c.1 = a j}) = ∏ j, g (a j) := by
        rw [Fintype.card_pi]; simp only [hfib]
      rw [← hcard, ← Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun j (c : γ) => c.1 = a j))]
      rw [Fintype.card_subtype]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q']
      constructor
      · rintro ⟨_, h⟩; intro j; exact congrFun h j
      · intro h
        have : (fun j => (w j).1) = a := funext h
        exact ⟨by rw [this]; exact hQa, this⟩
    · rw [Finset.card_eq_zero]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q', Finset.notMem_empty,
        iff_false, not_and]
      intro hw heq
      exact hQa (heq ▸ hw)
  have h2 : Fintype.card {c : γ // Q' (fun _ => c)} = ∑ c : β, if Q (fun _ => c) then g c else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Q']
    split_ifs <;> simp
  rw [h1, h2] at hA
  exact hA

/-- Lemma B over the integers: a divisibility statement. -/
lemma sum_rot_int_dvd {p : ℕ} (hp : p.Prime) {β : Type} [Fintype β] [DecidableEq β]
    (Q : (Fin p → β) → Prop) [DecidablePred Q] (hQ : ∀ v, Q (v ∘ finRotate p) ↔ Q v)
    (g : β → ℤ) :
    (p : ℤ) ∣ (∑ a : Fin p → β, if Q a then ∏ j, g (a j) else 0)
      - ∑ c : β, if Q (fun _ => c) then g c else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  let g' : β → ℕ := fun c => ((g c : ZMod p)).val
  have hgg : ∀ c, ((g c : ℤ) : ZMod p) = ((g' c : ℕ) : ZMod p) :=
    fun c => (ZMod.natCast_zmod_val _).symm
  have hB := sum_rot_modEq hp Q hQ g'
  rw [← ZMod.natCast_eq_natCast_iff] at hB
  push_cast at hB ⊢
  simp only [hgg]
  exact hB

section Bd

variable {α : Type} [Fintype α] [DecidableEq α] {n d p : ℕ}

/-- Integer-valued vectors of `B_d`. -/
def ofInt (X : (S : Sd n d) → (↥S.1 → α) → ℤ) : Bd α n d := fun S a => (X S a : ℚ)

/-- The integer value of `T_t(x, …, x)` at `(S, b)` for an integer vector `x`. -/
def ZT (t : (Fin p → α) → α) (X : (S : Sd n d) → (↥S.1 → α) → ℤ) (S : Sd n d)
    (b : ↥S.1 → α) : ℤ :=
  ∑ a : Fin p → (↥S.1 → α), if (fun x => t (fun j => a j x)) = b then ∏ j, X S (a j) else 0

lemma Tt_ofInt (t : (Fin p → α) → α) (X : (S : Sd n d) → (↥S.1 → α) → ℤ) (S : Sd n d)
    (b : ↥S.1 → α) : Tt t (fun _ => ofInt X) S b = (ZT t X S b : ℚ) := by
  unfold Tt ofInt ZT
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

lemma cong_T (hp : p.Prime) (t : (Fin p → α) → α) (hti : IsIdempotent t) (htc : IsCyclic t)
    (X : (S : Sd n d) → (↥S.1 → α) → ℤ) (S : Sd n d) (b : ↥S.1 → α) :
    (p : ℤ) ∣ X S b - ZT t X S b := by
  have hQ : ∀ v : Fin p → (↥S.1 → α), ((fun x => t (fun j => (v ∘ finRotate p) j x)) = b) ↔
      ((fun x => t (fun j => v j x)) = b) := by
    intro v
    have : (fun x => t (fun j => (v ∘ finRotate p) j x)) = (fun x => t (fun j => v j x)) :=
      funext fun x => (htc.2 (fun j => v j x)).symm
    rw [this]
  have h := sum_rot_int_dvd hp (fun a : Fin p → (↥S.1 → α) => (fun x => t (fun j => a j x)) = b)
    hQ (X S)
  have hconst : ∀ c : ↥S.1 → α, ((fun x => t (fun _ : Fin p => c x)) = b) ↔ c = b := by
    intro c
    have : (fun x => t (fun _ : Fin p => c x)) = c := funext fun x => hti (c x)
    rw [this]
  simp only [hconst, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h2 := dvd_neg.mpr h
  rw [neg_sub] at h2
  exact h2

/-- `x - T_t(x, …, x) ∈ p · ℤ^N` for integer vectors `x`. -/
lemma cong_vec (hp : p.Prime) (t : (Fin p → α) → α) (hti : IsIdempotent t) (htc : IsCyclic t)
    (X : (S : Sd n d) → (↥S.1 → α) → ℤ) :
    ∃ U : (S : Sd n d) → (↥S.1 → α) → ℤ, ofInt X - Tt t (fun _ => ofInt X) = (p : ℚ) • ofInt U := by
  have h : ∀ S b, ∃ m : ℤ, X S b - ZT t X S b = p * m := fun S b => cong_T hp t hti htc X S b
  choose U hU using h
  refine ⟨U, ?_⟩
  funext S b
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Tt_ofInt]
  simp only [ofInt]
  exact_mod_cast hU S b

lemma common_den {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i, ∃ m : ℤ, (c : ℚ) * q i = m := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz), ?_⟩
  intro i
  refine ⟨(∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [← Rat.den_mul_eq_num (q i)]
  ring

lemma vec_common_den (y : Bd α n d) :
    ∃ c : ℕ, c ≠ 0 ∧ ∃ X : (S : Sd n d) → (↥S.1 → α) → ℤ, (c : ℚ) • y = ofInt X := by
  obtain ⟨c, hc, h⟩ := common_den (fun ij : (Σ S : Sd n d, (↥S.1 → α)) => y ij.1 ij.2)
  choose m hm using h
  refine ⟨c, hc, fun S a => m ⟨S, a⟩, ?_⟩
  funext S a
  simp only [Pi.smul_apply, smul_eq_mul, ofInt]
  exact hm ⟨S, a⟩

lemma functional_integral (f : Bd α n d →ₗ[ℚ] ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ X : (S : Sd n d) → (↥S.1 → α) → ℤ, ∃ m : ℤ, (N : ℚ) * f (ofInt X) = m := by
  classical
  let B := Pi.basis (fun S : Sd n d => Pi.basisFun ℚ (↥S.1 → α))
  obtain ⟨N, hN, h⟩ := common_den (fun ij => f (B ij))
  choose m hm using h
  refine ⟨N, hN, fun X => ⟨∑ ij, X ij.1 ij.2 * m ij, ?_⟩⟩
  have hexp : ∀ z : Bd α n d, f z = ∑ ij, z ij.1 ij.2 * f (B ij) := by
    intro z
    conv_lhs => rw [← B.sum_repr z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro ij _
    rw [map_smul, smul_eq_mul, Pi.basis_repr, Pi.basisFun_repr]
  rw [hexp, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro ij _
  rw [← hm ij]
  simp only [ofInt]
  ring


/-- The key lemma: a `T_t`-closed subspace is spanned by `T_t`-products of its elements;
here in the form: if all products of elements of `D` lie in `W ≤ D`, then `W = D`. -/
lemma key (hp : p.Prime) (t : (Fin p → α) → α) (hti : IsIdempotent t) (htc : IsCyclic t)
    (W D : Submodule ℚ (Bd α n d)) (hWD : W ≤ D)
    (hT : ∀ h : Fin p → Bd α n d, (∀ j, h j ∈ D) → Tt t h ∈ W) : D ≤ W := by
  intro y hyD
  by_contra hyW
  obtain ⟨f, hfy, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyW inferInstance
  have hf0 : ∀ w ∈ W, f w = 0 := by
    intro w hw
    have h1 : f w ∈ W.map f := Submodule.mem_map_of_mem hw
    rw [hfW] at h1
    exact (Submodule.mem_bot ℚ).mp h1
  obtain ⟨N, hN0, hN⟩ := functional_integral f
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdesc : ∀ k : ℕ, ∀ X : (S : Sd n d) → (↥S.1 → α) → ℤ, ofInt X ∈ D →
      ∃ m : ℤ, (N : ℚ) * f (ofInt X) = (p : ℚ) ^ k * m := by
    intro k
    induction k with
    | zero =>
      intro X _
      obtain ⟨m, hm⟩ := hN X
      exact ⟨m, by rw [hm, pow_zero, one_mul]⟩
    | succ k ih =>
      intro X hX
      obtain ⟨U, hU⟩ := cong_vec hp t hti htc X
      have hΦ : Tt t (fun _ => ofInt X) ∈ W := hT _ (fun _ => hX)
      have hUD : ofInt U ∈ D := by
        have h1 : (p : ℚ) • ofInt U ∈ D := by rw [← hU]; exact D.sub_mem hX (hWD hΦ)
        have h2 := D.smul_mem (p : ℚ)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hp0, one_smul] at h2
      obtain ⟨m, hm⟩ := ih U hUD
      refine ⟨m, ?_⟩
      have hfX : f (ofInt X) = (p : ℚ) * f (ofInt U) := by
        have h3 := congrArg f hU
        rw [map_sub, map_smul, hf0 _ hΦ, sub_zero, smul_eq_mul] at h3
        exact h3
      rw [hfX, pow_succ]
      calc (N : ℚ) * ((p : ℚ) * f (ofInt U)) = (p : ℚ) * ((N : ℚ) * f (ofInt U)) := by ring
        _ = (p : ℚ) * ((p : ℚ) ^ k * m) := by rw [hm]
        _ = (p : ℚ) ^ k * p * m := by ring
  have hzero : ∀ X : (S : Sd n d) → (↥S.1 → α) → ℤ, ofInt X ∈ D → f (ofInt X) = 0 := by
    intro X hX
    by_contra hne
    have hq : (N : ℚ) * f (ofInt X) ≠ 0 := mul_ne_zero (by exact_mod_cast hN0) hne
    obtain ⟨m, hm⟩ := hdesc (⌈|(N : ℚ) * f (ofInt X)|⌉₊) X hX
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, mul_zero] at hm
      exact hq hm
    have h1 : (1 : ℚ) ≤ |(m : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    set q : ℚ := (N : ℚ) * f (ofInt X) with hqdef
    have h2 : |q| < (p : ℚ) ^ ⌈|q|⌉₊ := by
      calc |q| ≤ (⌈|q|⌉₊ : ℚ) := Nat.le_ceil _
        _ < (p : ℚ) ^ ⌈|q|⌉₊ := by exact_mod_cast Nat.lt_pow_self hp.one_lt
    have h3 : |q| = (p : ℚ) ^ ⌈|q|⌉₊ * |(m : ℚ)| := by
      conv_lhs => rw [hm]
      rw [abs_mul, abs_pow, Nat.abs_cast]
    have h4 : (0 : ℚ) < (p : ℚ) ^ ⌈|q|⌉₊ := by positivity
    nlinarith
  obtain ⟨c, hc0, X, hX⟩ := vec_common_den y
  have hXD : ofInt X ∈ D := by rw [← hX]; exact D.smul_mem _ hyD
  have h5 := hzero X hXD
  rw [← hX, map_smul, smul_eq_mul] at h5
  exact hfy ((mul_eq_zero.mp h5).resolve_left (by exact_mod_cast hc0))

lemma prod_update (h : Fin p → Bd α n d) (i : Fin p) (w : Bd α n d) (S : Sd n d)
    (a : Fin p → (↥S.1 → α)) :
    ∏ j, (Function.update h i w j) S (a j)
      = w S (a i) * ∏ j ∈ Finset.univ.erase i, h j S (a j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma Tt_update_add (t : (Fin p → α) → α) (h : Fin p → Bd α n d) (i : Fin p)
    (x y : Bd α n d) :
    Tt t (Function.update h i (x + y))
      = Tt t (Function.update h i x) + Tt t (Function.update h i y) := by
  funext S b
  simp only [Tt, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [prod_update, prod_update, prod_update, Pi.add_apply, Pi.add_apply, add_mul]
  · rw [add_zero]

lemma upd_mem {M : Submodule ℚ (Bd α n d)} (h : Fin p → Bd α n d) (hh : ∀ j, h j ∈ M)
    (i : Fin p) (w : Bd α n d) (hw : w ∈ M) : ∀ j, Function.update h i w j ∈ M := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact hw
  · rw [Function.update_of_ne hj]; exact hh j

end Bd

end P2M_8038ddb9

open P2M_8038ddb9 in
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n d p : ℕ} (hp : p.Prime) (t : (Fin p → α) → α)
    (hti : IsIdempotent t) (htc : IsCyclic t) (H : Submodule ℚ (Bd α n d))
    (hH : ClosedUnder t H) (J K L : Submodule ℚ (Bd α n d))
    (hJ : Absorbing t H J) (hK : Absorbing t H K) (hL : Absorbing t H L) :
    J ⊓ (K ⊔ L) = (J ⊓ K) ⊔ (J ⊓ L) ∧ (J ⊔ L) ⊓ (K ⊔ L) = (J ⊓ K) ⊔ L := by
  have h2 : 2 ≤ p := htc.1
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have h01 : i0 ≠ i1 := h10.symm
  have hJH := hJ.1
  have hKH := hK.1
  have hLH := hL.1
  constructor
  · apply le_antisymm
    · apply key hp t hti htc ((J ⊓ K) ⊔ (J ⊓ L)) (J ⊓ (K ⊔ L))
      · exact le_inf (sup_le inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
      · intro h hh
        have hhJ : ∀ j, h j ∈ J := fun j => (Submodule.mem_inf.mp (hh j)).1
        have hhH : ∀ j, h j ∈ H := fun j => hJH (hhJ j)
        obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp (hh i0)).2
        have hupd : h = Function.update h i0 (k + l) := by rw [hkl, Function.update_eq_self]
        rw [hupd, Tt_update_add]
        apply Submodule.add_mem_sup
        · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · apply hJ.2 _ (upd_mem h hhH i0 k (hKH hk))
            exact ⟨i1, by rw [Function.update_of_ne h10]; exact hhJ i1⟩
          · apply hK.2 _ (upd_mem h hhH i0 k (hKH hk))
            exact ⟨i0, by rw [Function.update_self]; exact hk⟩
        · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · apply hJ.2 _ (upd_mem h hhH i0 l (hLH hl))
            exact ⟨i1, by rw [Function.update_of_ne h10]; exact hhJ i1⟩
          · apply hL.2 _ (upd_mem h hhH i0 l (hLH hl))
            exact ⟨i0, by rw [Function.update_self]; exact hl⟩
    · exact le_inf (sup_le inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  · apply le_antisymm
    · apply key hp t hti htc ((J ⊓ K) ⊔ L) ((J ⊔ L) ⊓ (K ⊔ L))
      · exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
      · intro h hh
        have hhH : ∀ j, h j ∈ H := fun j => (sup_le hJH hLH) (Submodule.mem_inf.mp (hh j)).1
        obtain ⟨j0, hj0, l0, hl0, hjl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp (hh i0)).1
        obtain ⟨k1, hk1, l1, hl1, hkl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp (hh i1)).2
        have hupd : h = Function.update h i0 (j0 + l0) := by rw [hjl, Function.update_eq_self]
        rw [hupd, Tt_update_add]
        apply Submodule.add_mem
        · set h' := Function.update h i0 j0 with hh'
          have hh'H : ∀ j, h' j ∈ H := upd_mem h hhH i0 j0 (hJH hj0)
          have hupd' : h' = Function.update h' i1 (k1 + l1) := by
            rw [hkl]
            have : h' i1 = h i1 := by rw [hh', Function.update_of_ne h10]
            rw [← this, Function.update_eq_self]
          rw [hupd', Tt_update_add]
          apply Submodule.add_mem
          · apply Submodule.mem_sup_left
            refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
            · apply hJ.2 _ (upd_mem h' hh'H i1 k1 (hKH hk1))
              refine ⟨i0, ?_⟩
              rw [Function.update_of_ne h01, hh', Function.update_self]
              exact hj0
            · apply hK.2 _ (upd_mem h' hh'H i1 k1 (hKH hk1))
              exact ⟨i1, by rw [Function.update_self]; exact hk1⟩
          · apply Submodule.mem_sup_right
            apply hL.2 _ (upd_mem h' hh'H i1 l1 (hLH hl1))
            exact ⟨i1, by rw [Function.update_self]; exact hl1⟩
        · apply Submodule.mem_sup_right
          apply hL.2 _ (upd_mem h hhH i0 l0 (hLH hl0))
          exact ⟨i0, by rw [Function.update_self]; exact hl0⟩
    · exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
