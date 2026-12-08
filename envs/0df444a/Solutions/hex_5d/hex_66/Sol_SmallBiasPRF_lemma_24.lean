-- Prove2me | solution 1 for SmallBiasPRF.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:40:02.112295+00:00
-- url     : https://prove2.me/submissions/56fae2cd-226b-4431-b3b7-93f7d18b25e2

import Mathlib
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly

open Module SmallBiasPRF

namespace Aux24

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Finset (Fin n → ZMod 2)} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharP K 2]

/-! ### multiplication right-linearity -/

lemma mul_comm' (P Q : MLPoly ι K) : MLPoly.mul P Q = MLPoly.mul Q P := by
  funext I
  simp only [MLPoly.mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b ∪ a = I
  · rw [if_pos h, if_pos (show a ∪ b = I by rwa [Finset.union_comm]), mul_comm]
  · rw [if_neg h, if_neg (show ¬ a ∪ b = I by rwa [Finset.union_comm])]

lemma mul_add_right (P Q Q' : MLPoly ι K) :
    MLPoly.mul P (Q + Q') = MLPoly.mul P Q + MLPoly.mul P Q' := by
  rw [mul_comm' P (Q + Q'), MLPoly.mul_add_left, mul_comm' Q P, mul_comm' Q' P]

lemma mul_smul_right (c : K) (P Q : MLPoly ι K) :
    MLPoly.mul P (c • Q) = c • MLPoly.mul P Q := by
  rw [mul_comm' P (c • Q), MLPoly.mul_smul_left, mul_comm' Q P]

lemma mul_sum_right {σ : Type*} (P : MLPoly ι K) (s : Finset σ) (f : σ → MLPoly ι K) :
    MLPoly.mul P (∑ x ∈ s, f x) = ∑ x ∈ s, MLPoly.mul P (f x) := by
  classical
  induction s using Finset.induction with
  | empty => funext I; simp only [Finset.sum_empty, MLPoly.mul, Pi.zero_apply, mul_zero, ite_self,
      Finset.sum_const_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add_right, ih]

/-! ### degree toolkit -/

lemma deg_le_iff (P : MLPoly ι K) (m : ℕ) : P.deg ≤ m ↔ ∀ I, P I ≠ 0 → I.card ≤ m := by
  rw [MLPoly.deg, Finset.sup_le_iff]
  constructor
  · intro h I hI; exact h I (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hI)
  · intro h I hI; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI; exact h I hI

lemma le_deg_of_ne (P : MLPoly ι K) (I : Finset ι) (h : P I ≠ 0) : I.card ≤ P.deg := by
  rw [MLPoly.deg]; apply Finset.le_sup
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h

lemma deg_lt_coeff_zero (P : MLPoly ι K) (I : Finset ι) (h : P.deg < I.card) : P I = 0 := by
  by_contra hne; exact absurd (le_deg_of_ne P I hne) (by omega)

lemma deg_add_le (P Q : MLPoly ι K) : (P + Q).deg ≤ max P.deg Q.deg := by
  rw [deg_le_iff]; intro I hI
  rw [Pi.add_apply] at hI
  by_cases hP : P I = 0
  · rw [hP, zero_add] at hI; exact le_trans (le_deg_of_ne Q I hI) (le_max_right _ _)
  · exact le_trans (le_deg_of_ne P I hP) (le_max_left _ _)

lemma deg_smul_le (c : K) (P : MLPoly ι K) : (c • P).deg ≤ P.deg := by
  rw [deg_le_iff]; intro I hI
  rw [Pi.smul_apply, smul_eq_mul] at hI
  exact le_deg_of_ne P I (fun h => hI (by rw [h, mul_zero]))

lemma deg_mul_le (P Q : MLPoly ι K) : (MLPoly.mul P Q).deg ≤ P.deg + Q.deg := by
  rw [deg_le_iff]; intro I hI
  simp only [MLPoly.mul] at hI
  obtain ⟨J, _, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  obtain ⟨L', _, hL'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  by_cases hcond : J ∪ L' = I
  · rw [if_pos hcond] at hL'
    have hPJ : P J ≠ 0 := fun h => hL' (by rw [h, zero_mul])
    have hQL : Q L' ≠ 0 := fun h => hL' (by rw [h, mul_zero])
    calc I.card = (J ∪ L').card := by rw [hcond]
      _ ≤ J.card + L'.card := Finset.card_union_le _ _
      _ ≤ P.deg + Q.deg := Nat.add_le_add (le_deg_of_ne P J hPJ) (le_deg_of_ne Q L' hQL)
  · rw [if_neg hcond] at hL'; exact absurd rfl hL'

lemma deg_linPoly_le_one (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) : (linPoly X L : MLPoly ι K).deg ≤ 1 := by
  rw [deg_le_iff]; intro I hI
  simp only [linPoly] at hI
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  by_cases hI1 : I = {i}
  · simp [hI1]
  · rw [if_neg hI1] at hi; exact absurd rfl hi

lemma deg_le_card (P : MLPoly ι K) : P.deg ≤ Fintype.card ι := by
  rw [deg_le_iff]; intro I _; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ I)

lemma deg_eq_of (P : MLPoly ι K) (m : ℕ) (hle : P.deg ≤ m) (I : Finset ι) (hc : I.card = m)
    (hne : P I ≠ 0) : P.deg = m :=
  le_antisymm hle (hc ▸ le_deg_of_ne P I hne)

/-! ### linPoly · delta -/

lemma lpsingle (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (i₀ : ι) :
    linPoly X L ({i₀} : Finset ι) = ZMod.castHom (dvd_refl 2) K (X.repr L i₀) := by
  rw [linPoly, Finset.sum_eq_single i₀]
  · rw [if_pos rfl]
  · intro j _ hj; rw [if_neg]; intro h; exact hj (Finset.singleton_injective h).symm
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma lpnon (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (A : Finset ι) (hA : ∀ i, A ≠ {i}) :
    linPoly X L A = (0 : K) := by
  rw [linPoly]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (hA i)]

lemma inner_sum (Q : MLPoly ι K) (Kset : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ Kset) :
    (∑ Bb ∈ Kset.powerset, if ({i₀} : Finset ι) ∪ Bb = Kset then Q Bb else 0)
      = Q (Kset \ {i₀}) + Q Kset := by
  classical
  rw [← Finset.sum_filter]
  have hf : Kset.powerset.filter (fun Bb => ({i₀} : Finset ι) ∪ Bb = Kset)
      = {Kset \ {i₀}, Kset} := by
    ext Bb
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hun⟩
      by_cases hmem : i₀ ∈ Bb
      · right
        have hbb : ({i₀} : Finset ι) ∪ Bb = Bb := by
          rw [Finset.union_eq_right]; exact Finset.singleton_subset_iff.mpr hmem
        rw [hbb] at hun; exact hun
      · left
        apply Finset.Subset.antisymm
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨hsub hx, fun he => hmem (he ▸ hx)⟩
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
          have hxk := hx.1
          rw [← hun, Finset.mem_union, Finset.mem_singleton] at hxk
          rcases hxk with h | h
          · exact absurd h hx.2
          · exact h
    · rintro (rfl | rfl)
      · refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hi₀)
      · refine ⟨Finset.Subset.refl _, ?_⟩
        rw [Finset.union_eq_right]; exact Finset.singleton_subset_iff.mpr hi₀
  rw [hf]
  have hne : Kset \ {i₀} ∉ ({Kset} : Finset (Finset ι)) := by
    rw [Finset.mem_singleton]
    intro he
    have hmem2 : i₀ ∈ Kset \ {i₀} := by rw [he]; exact hi₀
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hmem2
    exact hmem2.2 rfl
  rw [Finset.sum_insert hne, Finset.sum_singleton]

lemma mul_linPoly_coeff_gen (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (Q : MLPoly ι K) (I : Finset ι) :
    MLPoly.mul (linPoly X L) Q I
      = ∑ i ∈ I, (ZMod.castHom (dvd_refl 2) K (X.repr L i)) * (Q (I \ {i}) + Q I) := by
  classical
  have key : ∀ A ∈ I.powerset,
      (∑ Bb ∈ I.powerset, if A ∪ Bb = I then linPoly X L A * Q Bb else 0)
      = ∑ i ∈ I, (if A = {i} then
          (ZMod.castHom (dvd_refl 2) K (X.repr L i)) * (Q (I \ {i}) + Q I) else 0) := by
    intro A hA
    by_cases hsing : ∃ i, A = {i}
    · obtain ⟨i₀, rfl⟩ := hsing
      have hi₀ : i₀ ∈ I := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hA)
      rw [show (∑ Bb ∈ I.powerset, if ({i₀} : Finset ι) ∪ Bb = I
            then linPoly X L {i₀} * Q Bb else 0)
          = linPoly X L {i₀} * ∑ Bb ∈ I.powerset,
              if ({i₀} : Finset ι) ∪ Bb = I then Q Bb else 0 from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Bb _ => ?_); split_ifs <;> ring]
      rw [lpsingle X L i₀, inner_sum Q I i₀ hi₀]
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos rfl]
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Finset.singleton_injective h).symm
      · intro h; exact absurd hi₀ h
    · push_neg at hsing
      rw [lpnon X L A hsing]
      rw [show (∑ Bb ∈ I.powerset, if A ∪ Bb = I then (0 : K) * Q Bb else 0) = 0 from by
        apply Finset.sum_eq_zero; intro Bb _; split_ifs <;> simp]
      symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg (hsing i)]
  rw [MLPoly.mul, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_ite_eq' I.powerset {i}
    (fun _ => (ZMod.castHom (dvd_refl 2) K (X.repr L i)) * (Q (I \ {i}) + Q I))]
  rw [if_pos (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi))]

lemma mul_linPoly_delta (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (v : VB B) (hone : (1 : K) + 1 = 0) :
    MLPoly.mul (linPoly X L) (delta X v)
      = (ZMod.castHom (dvd_refl 2) K (L v)) • (delta X v : MLPoly ι K) := by
  classical
  have huu : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hLv : (ZMod.castHom (dvd_refl 2) K) (L v)
      = ∑ i ∈ onesOf X v, (ZMod.castHom (dvd_refl 2) K) (X.repr L i) := by
    have hrepr : L v = ∑ i, (X.repr L i) * (X i v) := by
      conv_lhs => rw [← X.sum_repr L]
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hrepr, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => X i v = 1)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ X i v = 1),
        (ZMod.castHom (dvd_refl 2) K) (X.repr L i * X i v) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.mem_filter] at hi
      have hxv : X i v = 0 := by rcases huu (X i v) with h | h; exacts [h, absurd h hi.2]
      rw [map_mul, hxv, map_zero, mul_zero]
    rw [hz, add_zero]
    refine Finset.sum_congr (by rw [onesOf]) (fun i hi => ?_)
    rw [onesOf, Finset.mem_filter] at hi
    rw [map_mul, hi.2, map_one, mul_one]
  funext I
  rw [mul_linPoly_coeff_gen X L (delta X v) I, Pi.smul_apply, smul_eq_mul]
  simp only [delta]
  by_cases hsub : onesOf X v ⊆ I
  · rw [if_pos hsub, mul_one, hLv]
    rw [show (∑ i ∈ I, (ZMod.castHom (dvd_refl 2) K (X.repr L i)) *
          ((if onesOf X v ⊆ I \ {i} then (1 : K) else 0) + 1))
        = ∑ i ∈ I, (if i ∈ onesOf X v then (ZMod.castHom (dvd_refl 2) K (X.repr L i)) else 0)
        from ?_]
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hio : i ∈ onesOf X v
      · rw [if_pos hio, if_neg (show ¬ onesOf X v ⊆ I \ {i} from ?_)]
        · ring
        · intro h; have := h hio; rw [Finset.mem_sdiff, Finset.mem_singleton] at this
          exact this.2 rfl
      · rw [if_neg hio, if_pos (show onesOf X v ⊆ I \ {i} from ?_)]
        · rw [hone]; ring
        · intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨hsub hx, fun he => hio (he ▸ hx)⟩
  · rw [if_neg hsub, mul_zero]
    apply Finset.sum_eq_zero; intro i _
    rw [if_neg (fun h => hsub (h.trans Finset.sdiff_subset))]
    ring

/-! ### chi multiplicativity -/

lemma pow_val_add (ω : K) (hω3 : ω ^ 3 = 1) (x y : ZMod 3) :
    ω ^ ((x + y).val) = ω ^ x.val * ω ^ y.val := by
  have h3 : ω ^ ((x.val + y.val) % 3) = ω ^ (x.val + y.val) := by
    conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) 3]
    rw [pow_add, pow_mul, hω3, one_pow, one_mul]
  rw [ZMod.val_add, h3, pow_add]

/-! ### the key update identity -/

lemma key_update (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B))) (ω : K)
    (S' : (Fin n → ZMod 2) → ZMod 3) (L : Module.Dual (ZMod 2) (VB B)) (ρ : ZMod 3)
    (h2 : (2 : K) = 0) (hω3 : ω ^ 3 = 1) :
    statePoly X ω (addUpd S' ρ (updOfDual L))
      = statePoly X ω S' + (ω ^ ρ.val + 1) • MLPoly.mul (linPoly X L) (statePoly X ω S') := by
  classical
  have hone : (1 : K) + 1 = 0 := by rw [← two_mul, mul_one, h2]
  have huu : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hC : MLPoly.mul (linPoly X L) (statePoly X ω S')
      = ∑ a ∈ B.attach, ω ^ (S' a.1).val •
          ((ZMod.castHom (dvd_refl 2) K) (L (toVB B a.2)) • (delta X (toVB B a.2) : MLPoly ι K)) := by
    rw [statePoly, mul_sum_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_right, mul_linPoly_delta X L (toVB B a.2) hone]
  rw [hC, statePoly, statePoly, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hUa : updOfDual L a.1 = L (toVB B a.2) := by
    rw [updOfDual, dif_pos (show (a.1 : Fin n → ZMod 2) ∈ VB B from Submodule.subset_span a.2)]
    rfl
  rcases huu (L (toVB B a.2)) with hu | hu
  · rw [show (addUpd S' ρ (updOfDual L)) a.1 = S' a.1 + ρ * lift3 (updOfDual L a.1) from rfl,
        hUa, hu]
    simp only [lift3, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, map_zero, zero_smul,
      smul_zero]
  · rw [show (addUpd S' ρ (updOfDual L)) a.1 = S' a.1 + ρ * lift3 (updOfDual L a.1) from rfl,
        hUa, hu]
    rw [show lift3 (1 : ZMod 2) = (1 : ZMod 3) from rfl, mul_one]
    rw [pow_val_add ω hω3 (S' a.1) ρ, map_one, one_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination (-(ω ^ (S' a.1).val)) * h2

end Aux24

open Aux24

theorem solution (n : ℕ) [NeZero n] (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (S : (Fin n → ZMod 2) → ZMod 3) (L : Module.Dual (ZMod 2) (VB B)) :
    (∀ ρ : ZMod 3, ρ ≠ 0 →
        (L ∉ Nspace X ω S → gap X ω (addUpd S ρ (updOfDual L)) + 1 = gap X ω S) ∧
        (L ∈ Nspace X ω S →
          gap X ω (addUpd S ρ (updOfDual L)) = gap X ω S ∨
            gap X ω (addUpd S ρ (updOfDual L)) = gap X ω S + 1)) ∧
      ¬ (gap X ω S < gap X ω (addUpd S 1 (updOfDual L)) ∧
          gap X ω S < gap X ω (addUpd S 2 (updOfDual L))) := by
  classical
  -- scalar facts
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hone : (1 : K) + 1 = 0 := by rw [← two_mul, mul_one, h2]
  have hneg : ∀ x : K, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  have hadd : ∀ x : K, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω + 1) * hω - (ω ^ 2 + ω + 1) * h2
  have homs : ω + ω ^ 2 = 1 := by linear_combination hω - h2
  have hω_ne1 : ω ≠ 1 := by
    intro h; rw [h] at hω
    have : (1 : K) = 0 := by linear_combination hω - hone
    exact one_ne_zero this
  have hωp1 : ω + 1 ≠ 0 := by
    intro h; exact hω_ne1 (by linear_combination h - hone)
  have one_plus_pow_ne : ∀ ρ : ZMod 3, ρ ≠ 0 → ω ^ ρ.val + 1 ≠ 0 := by
    intro ρ hρ
    have h0 : ρ.val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact hρ
    have h3 : ρ.val < 3 := ZMod.val_lt ρ
    have hv : ρ.val = 1 ∨ ρ.val = 2 := by omega
    rcases hv with hv | hv
    · rw [hv, pow_one]; exact hωp1
    · rw [hv]
      have : ω ^ 2 + 1 = (ω + 1) ^ 2 := by linear_combination (-ω) * h2
      rw [this]; exact pow_ne_zero 2 hωp1
  -- D bound
  have hcardι : Fintype.card ι = Module.finrank (ZMod 2) (VB B) :=
    (Module.finrank_eq_card_basis X).symm.trans Subspace.dual_finrank_eq
  have hD : ∀ S' : (Fin n → ZMod 2) → ZMod 3,
      (statePoly X ω S').deg ≤ Module.finrank (ZMod 2) (VB B) := by
    intro S'; rw [← hcardι]; exact Aux24.deg_le_card _
  -- membership unfolds
  have memN : ∀ (S' : (Fin n → ZMod 2) → ZMod 3) (L' : Module.Dual (ZMod 2) (VB B)),
      (L' ∈ Nspace X ω S') ↔
        (MLPoly.mul (linPoly X L') (statePoly X ω S')).homPart ((statePoly X ω S').deg + 1) = 0 := by
    intro S' L'; rfl
  -- degree goes up by 1 when L ∉ N
  have deg_down : ∀ (S' : (Fin n → ZMod 2) → ZMod 3) (ρ : ZMod 3), ρ ≠ 0 →
      L ∉ Nspace X ω S' →
      (statePoly X ω (addUpd S' ρ (updOfDual L))).deg = (statePoly X ω S').deg + 1 := by
    intro S' ρ hρ hLN
    set d := (statePoly X ω S').deg with hd
    set C := MLPoly.mul (linPoly X L) (statePoly X ω S') with hCdef
    have hCub : C.deg ≤ d + 1 := by
      rw [hCdef]; refine le_trans (Aux24.deg_mul_le _ _) ?_
      have := Aux24.deg_linPoly_le_one X L (K := K); omega
    have hHP : C.homPart (d + 1) ≠ 0 := by
      intro h; apply hLN; rw [memN]; rw [← hd, ← hCdef]; exact h
    obtain ⟨I₀, hI₀ne⟩ := Function.ne_iff.mp hHP
    have hcard₀ : I₀.card = d + 1 := by
      by_contra hc; apply hI₀ne; simp only [MLPoly.homPart, if_neg hc, Pi.zero_apply]
    have hCI₀ : C I₀ ≠ 0 := by
      intro h; apply hI₀ne; simp only [MLPoly.homPart, if_pos hcard₀, Pi.zero_apply]; exact h
    rw [key_update X ω S' L ρ h2 hω3]
    apply Aux24.deg_eq_of _ (d + 1) ?_ I₀ hcard₀ ?_
    · refine le_trans (Aux24.deg_add_le _ _) ?_
      rw [← hd]
      exact max_le (by omega) (le_trans (Aux24.deg_smul_le _ _) hCub)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Aux24.deg_lt_coeff_zero (statePoly X ω S') I₀ (by rw [← hd, hcard₀]; omega), zero_add]
      exact mul_ne_zero (one_plus_pow_ne ρ hρ) hCI₀
  -- degree does not go up when L ∈ N
  have deg_up : ∀ (S' : (Fin n → ZMod 2) → ZMod 3) (ρ : ZMod 3), ρ ≠ 0 →
      L ∈ Nspace X ω S' →
      (statePoly X ω (addUpd S' ρ (updOfDual L))).deg ≤ (statePoly X ω S').deg := by
    intro S' ρ hρ hLN
    set d := (statePoly X ω S').deg with hd
    set C := MLPoly.mul (linPoly X L) (statePoly X ω S') with hCdef
    have hCub : C.deg ≤ d + 1 := by
      rw [hCdef]; refine le_trans (Aux24.deg_mul_le _ _) ?_
      have := Aux24.deg_linPoly_le_one X L (K := K); omega
    have hHP : C.homPart (d + 1) = 0 := by
      have hmem := (memN S' L).mp hLN; rw [← hd, ← hCdef] at hmem; exact hmem
    have hCle : C.deg ≤ d := by
      rw [Aux24.deg_le_iff]; intro I hI
      have hub : I.card ≤ d + 1 := le_trans (Aux24.le_deg_of_ne C I hI) hCub
      have hne : I.card ≠ d + 1 := by
        intro he; apply hI
        have := congrFun hHP I; simp only [MLPoly.homPart, if_pos he, Pi.zero_apply] at this
        exact this
      omega
    rw [key_update X ω S' L ρ h2 hω3]
    refine le_trans (Aux24.deg_add_le _ _) ?_
    rw [← hd]
    exact max_le (le_refl _) (le_trans (Aux24.deg_smul_le _ _) hCle)
  -- reverse update
  have hrev : ∀ ρ : ZMod 3, addUpd (addUpd S ρ (updOfDual L)) (-ρ) (updOfDual L) = S := by
    intro ρ; funext a; simp only [addUpd]; ring
  refine ⟨fun ρ hρ => ⟨fun hLN => ?_, fun hLN => ?_⟩, ?_⟩
  · -- clause 1
    have hdeg := deg_down S ρ hρ hLN
    rw [gap, gap]
    have h1 := hD (addUpd S ρ (updOfDual L)); omega
  · -- clause 2
    have hlow := deg_up S ρ hρ hLN
    by_cases hT : L ∈ Nspace X ω (addUpd S ρ (updOfDual L))
    · have hup2 := deg_up (addUpd S ρ (updOfDual L)) (-ρ) (neg_ne_zero.mpr hρ) hT
      rw [hrev ρ] at hup2
      left; rw [gap, gap]; omega
    · have hdn2 := deg_down (addUpd S ρ (updOfDual L)) (-ρ) (neg_ne_zero.mpr hρ) hT
      rw [hrev ρ] at hdn2
      right; rw [gap, gap]
      have h1 := hD (addUpd S ρ (updOfDual L)); have h0 := hD S; omega
  · -- at most one ρ increases
    rintro ⟨h1, h2'⟩
    have hd1 : (statePoly X ω (addUpd S 1 (updOfDual L))).deg < (statePoly X ω S).deg := by
      rw [gap, gap] at h1; have := hD (addUpd S 1 (updOfDual L)); have := hD S; omega
    have hd2 : (statePoly X ω (addUpd S 2 (updOfDual L))).deg < (statePoly X ω S).deg := by
      rw [gap, gap] at h2'; have := hD (addUpd S 2 (updOfDual L)); have := hD S; omega
    have hdpos : 0 < (statePoly X ω S).deg := lt_of_le_of_lt (Nat.zero_le _) hd1
    -- witness
    have hne : (Finset.univ.filter (fun I => statePoly X ω S I ≠ 0)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hempty
      rw [MLPoly.deg, hempty, Finset.sup_empty] at hdpos
      exact absurd hdpos (by simp)
    obtain ⟨J, hJmem, hJsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hJc : J.card = (statePoly X ω S).deg := by rw [MLPoly.deg]; exact hJsup.symm
    have hJne : statePoly X ω S J ≠ 0 := (Finset.mem_filter.mp hJmem).2
    set C := MLPoly.mul (linPoly X L) (statePoly X ω S) with hCdef
    have e1 : statePoly X ω (addUpd S 1 (updOfDual L)) J = 0 :=
      Aux24.deg_lt_coeff_zero _ J (by rw [hJc]; exact hd1)
    have e2 : statePoly X ω (addUpd S 2 (updOfDual L)) J = 0 :=
      Aux24.deg_lt_coeff_zero _ J (by rw [hJc]; exact hd2)
    rw [key_update X ω S L 1 h2 hω3] at e1
    rw [key_update X ω S L 2 h2 hω3] at e2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hCdef] at e1 e2
    rw [show ((1 : ZMod 3).val) = 1 from by decide, pow_one] at e1
    rw [show ((2 : ZMod 3).val) = 2 from by decide] at e2
    have f1 : statePoly X ω S J = (ω + 1) * C J := by
      rw [eq_neg_of_add_eq_zero_left e1, hneg]
    have f2 : statePoly X ω S J = (ω ^ 2 + 1) * C J := by
      rw [eq_neg_of_add_eq_zero_left e2, hneg]
    have heq : (ω + 1) * C J = (ω ^ 2 + 1) * C J := f1.symm.trans f2
    have h0 : (ω - ω ^ 2) * C J = 0 := by
      have e : (ω - ω ^ 2) = (ω + 1) - (ω ^ 2 + 1) := by ring
      rw [e, sub_mul, heq, sub_self]
    have hCJ : C J = 0 := by
      rw [sub_eq_add_neg, hneg, homs, one_mul] at h0; exact h0
    exact hJne (by rw [f1, hCJ, mul_zero])
