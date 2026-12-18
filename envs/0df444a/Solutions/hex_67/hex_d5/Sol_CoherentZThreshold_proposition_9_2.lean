-- Prove2me | solution 2 for CoherentZThreshold.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:56:10.94925+00:00
-- url     : https://prove2.me/submissions/62853621-c0ce-4c64-9d6f-ff41a89a11b6

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_98.hex_c8.Thm_CoherentZThreshold_lemma_5
import Theorems.hex_47.hex_0b.Thm_CoherentZThreshold_eq_101_102
import Theorems.hex_22.hex_b2.Thm_CoherentZThreshold_eq_116
import Theorems.hex_1f.hex_27.Thm_CoherentZThreshold_lemma_8
import Theorems.hex_0a.hex_f1.Thm_CoherentZThreshold_eq_118_119

open Matrix Filter Topology

open CoherentZThreshold

set_option autoImplicit false

namespace P9

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem sgn_mul (a b : ZMod 2) : sgn a * sgn b = sgn (a + b) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h10, h11]

theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn; split_ifs <;> simp

theorem sum_sgn {m : ℕ} (t : F2Vec m) :
    ∑ y : F2Vec m, sgn (t ⬝ᵥ y) = if t = 0 then (2 : ℂ) ^ m else 0 := by
  split_ifs with ht
  · subst ht
    simp [sgn, F2Vec]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact ht (funext hcon)
    have hti : t i = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hi
    set S := ∑ y : F2Vec m, sgn (t ⬝ᵥ y)
    have hS : S = -S := by
      have e : ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) = S :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2) : F2Vec m)) _ _ (fun y => rfl)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc S = ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) := e.symm
        _ = ∑ y : F2Vec m, -sgn (t ⬝ᵥ y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [dotProduct_add, dotProduct_single, hti, mul_one]
          rcases zmod2_cases (t ⬝ᵥ y) with h | h <;> rw [h] <;> simp [sgn, h10, h11]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this


variable {N : ℕ}

theorem fourier_add (f g : F2Vec N → ℂ) : CoherentZThreshold.fourier (f + g) = CoherentZThreshold.fourier f + CoherentZThreshold.fourier g := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [mul_add, Finset.sum_add_distrib]

theorem fourier_smul (c : ℂ) (f : F2Vec N → ℂ) : CoherentZThreshold.fourier (c • f) = c • CoherentZThreshold.fourier f := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_); ring

theorem fourier_sub (f g : F2Vec N → ℂ) : CoherentZThreshold.fourier (f - g) = CoherentZThreshold.fourier f - CoherentZThreshold.fourier g := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [mul_sub, Finset.sum_sub_distrib]

theorem fnorm_add_le (f g : F2Vec N → ℂ) : fourierOneNorm (f + g) ≤ fourierOneNorm f + fourierOneNorm g := by
  unfold fourierOneNorm
  rw [fourier_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun ξ _ => _root_.norm_add_le _ _)

theorem fnorm_sub_le (f g : F2Vec N → ℂ) : fourierOneNorm (f - g) ≤ fourierOneNorm f + fourierOneNorm g := by
  unfold fourierOneNorm
  rw [fourier_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun ξ _ => norm_sub_le _ _)

theorem fnorm_smul (c : ℂ) (f : F2Vec N → ℂ) : fourierOneNorm (c • f) = ‖c‖ * fourierOneNorm f := by
  unfold fourierOneNorm
  rw [fourier_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]

theorem fnorm_sum_le {ι : Type} (s : Finset ι) (f : ι → F2Vec N → ℂ) :
    fourierOneNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fourierOneNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold fourierOneNorm CoherentZThreshold.fourier
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (fnorm_add_le _ _).trans (by linarith)

theorem char_mul (ξ η y : F2Vec N) : character ξ y * character η y = character (ξ + η) y := by
  unfold character; rw [sgn_mul, add_dotProduct]

theorem inversion (f : F2Vec N → ℂ) (y : F2Vec N) : f y = ∑ ξ, character ξ y * CoherentZThreshold.fourier f ξ := by
  unfold CoherentZThreshold.fourier
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ y' : F2Vec N, ∑ ξ : F2Vec N, character ξ y * (((2 : ℂ) ^ N)⁻¹ * (character ξ y' * f y')) =
      ((2 : ℂ) ^ N)⁻¹ * f y' * ∑ ξ : F2Vec N, sgn ((y + y') ⬝ᵥ ξ) := by
    intro y'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    unfold character
    have : sgn (ξ ⬝ᵥ y) * sgn (ξ ⬝ᵥ y') = sgn ((y + y') ⬝ᵥ ξ) := by
      rw [sgn_mul, ← dotProduct_add, dotProduct_comm]
    rw [← this]; ring
  simp_rw [e, sum_sgn]
  rw [Finset.sum_eq_single y]
  · have : y + y = 0 := by
      funext i; simp only [Pi.add_apply, Pi.zero_apply]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _
    rw [if_pos this]
    field_simp
  · intro y' _ hy'
    rw [if_neg]
    · simp
    · intro h; apply hy'
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact h2 _ _ this
  · simp

theorem fourier_mul (f g : F2Vec N → ℂ) (ξ : F2Vec N) :
    CoherentZThreshold.fourier (f * g) ξ =
      ∑ η, CoherentZThreshold.fourier f η * CoherentZThreshold.fourier g (ξ + η) := by
  have hg : ∀ η, CoherentZThreshold.fourier g (ξ + η) =
      ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * character η y * g y := by
    intro η
    unfold CoherentZThreshold.fourier
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [char_mul]
  simp_rw [hg]
  have hL : CoherentZThreshold.fourier (f * g) ξ = ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * (f y * g y) := rfl
  rw [hL]
  have hR : ∑ η, CoherentZThreshold.fourier f η * (((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * character η y * g y) =
      ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * ((∑ η, character η y * CoherentZThreshold.fourier f η) * g y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun η _ => ?_))
    ring
  rw [hR]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← inversion f y]

theorem fnorm_mul_le (f g : F2Vec N → ℂ) : fourierOneNorm (f * g) ≤ fourierOneNorm f * fourierOneNorm g := by
  unfold fourierOneNorm
  simp_rw [fourier_mul]
  calc ∑ ξ, ‖∑ η, CoherentZThreshold.fourier f η * CoherentZThreshold.fourier g (ξ + η)‖ ≤ ∑ ξ, ∑ η, ‖CoherentZThreshold.fourier f η‖ * ‖CoherentZThreshold.fourier g (ξ + η)‖ := by
        apply Finset.sum_le_sum; intro ξ _
        refine (_root_.norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum (fun η _ => (norm_mul _ _).le)
    _ = ∑ η, ‖CoherentZThreshold.fourier f η‖ * ∑ ξ, ‖CoherentZThreshold.fourier g (ξ + η)‖ := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = ∑ η, ‖CoherentZThreshold.fourier f η‖ * ∑ ξ, ‖CoherentZThreshold.fourier g ξ‖ := by
        refine Finset.sum_congr rfl (fun η _ => ?_)
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight η) _ _ (fun ξ => rfl)
    _ = (∑ η, ‖CoherentZThreshold.fourier f η‖) * ∑ ξ, ‖CoherentZThreshold.fourier g ξ‖ := by rw [Finset.sum_mul]

end P9


namespace P9

variable {N : ℕ}

theorem fnorm_one : fourierOneNorm (fun _ : F2Vec N => (1 : ℂ)) = 1 := by
  unfold fourierOneNorm CoherentZThreshold.fourier
  have h : ∀ ξ : F2Vec N, ((2 : ℂ) ^ N)⁻¹ * ∑ y : F2Vec N, character ξ y * 1 = if ξ = 0 then 1 else 0 := by
    intro ξ
    simp only [mul_one]
    unfold character
    rw [sum_sgn]
    split_ifs
    · field_simp
    · simp
  simp_rw [h]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro ξ _ hξ; simp [hξ]
  · simp

theorem fnorm_prod_le {ι : Type} (s : Finset ι) (F : ι → F2Vec N → ℂ) :
    fourierOneNorm (∏ i ∈ s, F i) ≤ ∏ i ∈ s, fourierOneNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have : (1 : F2Vec N → ℂ) = fun _ => (1 : ℂ) := rfl
    rw [this, fnorm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (fnorm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem prod_sgn {ι : Type} (s : Finset ι) (v : ι → ZMod 2) : ∏ j ∈ s, sgn (v j) = sgn (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_mul]

end P9

namespace P9

variable {n mX mZ k : ℕ}

theorem wt_indicator (γ : Finset (Fin n)) : wt (indicator γ) = γ.card := by
  unfold wt supp indicator
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; by_contra hj; rw [if_neg hj] at h; exact absurd h (by decide)
  · intro hj; rw [if_pos hj]

theorem act_indep (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α α' μ : F2Vec k) (γ : Finset (Fin n))
    (hHX : C.HX *ᵥ indicator γ = 0) (hsmall : γ.card < C.dZ) (x : F2Vec mX) :
    activity C θ α' μ γ x = activity C θ α μ γ x := by
  have hOX : C.OX *ᵥ indicator γ = 0 := by
    by_contra hne
    have hmem : wt (indicator γ) ∈ {w : ℕ | ∃ e : F2Vec n, C.HX *ᵥ e = 0 ∧ C.OX *ᵥ e ≠ 0 ∧ w = wt e} :=
      ⟨indicator γ, hHX, hne, rfl⟩
    have := Nat.sInf_le hmem
    rw [wt_indicator] at this
    unfold CSSCode.dZ at hsmall
    omega
  have hsign : ∀ β : F2Vec k, ∏ j ∈ γ, sgn ((β ᵥ* C.OX) j) = 1 := by
    intro β
    rw [prod_sgn]
    have : ∑ j ∈ γ, (β ᵥ* C.OX) j = (β ᵥ* C.OX) ⬝ᵥ indicator γ := by
      unfold indicator
      simp [dotProduct, Finset.sum_ite_mem]
    rw [this, ← Matrix.dotProduct_mulVec, hOX, dotProduct_zero]
    simp [sgn]
  have hsplit : ∀ β : F2Vec k, activity C θ β μ γ x =
      (∏ j ∈ γ, sgn ((β ᵥ* C.OX) j)) * ∏ j ∈ γ, (Complex.I * (Real.tan (2 * θ j) : ℂ) * (Iind C μ j x : ℂ)) := by
    intro β
    unfold activity
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  rw [hsplit, hsplit, hsign, hsign]

end P9

namespace E133

variable {n : ℕ}

theorem inc_symm {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ γ' : Polymer H)
    (h : Incompatible H γ γ') : Incompatible H γ' γ := by
  unfold Incompatible at h ⊢
  intro ⟨hd, hna⟩
  apply h
  refine ⟨hd.symm, fun ha => hna ?_⟩
  obtain ⟨j, hj, j', hj', hA⟩ := ha
  exact ⟨j', hj', j, hj, hA.symm⟩

theorem inc_refl {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ : Polymer H) : Incompatible H γ γ := by
  unfold Incompatible
  intro ⟨hd, _⟩
  obtain ⟨v, hv⟩ := γ.2.1
  exact Finset.disjoint_left.mp hd hv hv

end E133

namespace P9

variable {N : ℕ}

theorem fnorm_nonneg (f : F2Vec N → ℂ) : 0 ≤ fourierOneNorm f :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem norm_character (ξ y : F2Vec N) : ‖character ξ y‖ = 1 := by
  unfold character sgn; split_ifs <;> simp

/-- The Wiener norm dominates the sup norm. -/
theorem norm_apply_le (f : F2Vec N → ℂ) (y : F2Vec N) : ‖f y‖ ≤ fourierOneNorm f := by
  rw [inversion f y]
  unfold fourierOneNorm
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [norm_mul, norm_character, one_mul]

theorem fnorm_mul_le' (f g : F2Vec N → ℂ) :
    fourierOneNorm (fun x => f x * g x) ≤ fourierOneNorm f * fourierOneNorm g :=
  fnorm_mul_le f g

/-- If `‖h‖_A < 1` then `1 + h` is invertible and `‖(1 + h)⁻¹‖_A ≤ (1 - ‖h‖_A)⁻¹`. -/
theorem fnorm_inv_le (h : F2Vec N → ℂ) (hh : fourierOneNorm h < 1) :
    (∀ x, 1 + h x ≠ 0) ∧ fourierOneNorm (fun x => (1 + h x)⁻¹) ≤ (1 - fourierOneNorm h)⁻¹ := by
  have hne : ∀ x, 1 + h x ≠ 0 := by
    intro x hx
    have h1 : h x = -1 := by linear_combination hx
    have := norm_apply_le h x
    rw [h1, norm_neg, norm_one] at this
    linarith
  refine ⟨hne, ?_⟩
  set u : F2Vec N → ℂ := fun x => (1 + h x)⁻¹ with hu
  have hrel : u = (fun _ => (1 : ℂ)) - h * u := by
    funext x
    simp only [hu, Pi.sub_apply, Pi.mul_apply]
    field_simp [hne x]
    ring
  have h1 : fourierOneNorm u ≤ 1 + fourierOneNorm h * fourierOneNorm u := by
    calc fourierOneNorm u = fourierOneNorm ((fun _ => (1 : ℂ)) - h * u) := by rw [← hrel]
      _ ≤ fourierOneNorm (fun _ : F2Vec N => (1 : ℂ)) + fourierOneNorm (h * u) := fnorm_sub_le _ _
      _ ≤ 1 + fourierOneNorm h * fourierOneNorm u := by
          rw [fnorm_one]; linarith [fnorm_mul_le h u]
  have hpos : 0 < 1 - fourierOneNorm h := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

end P9

namespace Dob

open RandKSATSample.Main

set_option linter.unusedSectionVars false

variable {P : Type} [Fintype P] [DecidableEq P] {M : ℕ}

open Classical in
/-- The partition function of the polymer gas restricted to the polymers of `Λ`, as a function of `x`. -/
noncomputable def Zs (inc : P → P → Prop) (w : P → F2Vec M → ℂ) (Λ : Finset P) (x : F2Vec M) : ℂ :=
  ∑ F ∈ Λ.powerset, if IsCompatibleFamily inc F then ∏ γ ∈ F, w γ x else 0

theorem Zs_empty (inc : P → P → Prop) (w : P → F2Vec M → ℂ) (x : F2Vec M) : Zs inc w ∅ x = 1 := by
  unfold Zs
  rw [Finset.powerset_empty, Finset.sum_singleton, if_pos]
  · simp
  · intro γ hγ; simp at hγ

theorem Zs_congr (inc : P → P → Prop) (v w : P → F2Vec M → ℂ) (Λ : Finset P)
    (h : ∀ γ ∈ Λ, v γ = w γ) (x : F2Vec M) : Zs inc v Λ x = Zs inc w Λ x := by
  unfold Zs
  refine Finset.sum_congr rfl (fun F hF => ?_)
  rw [Finset.mem_powerset] at hF
  split_ifs
  · exact Finset.prod_congr rfl (fun γ hγ => by rw [h γ (hF hγ)])
  · rfl

theorem compat_insert (inc : P → P → Prop) (hsymm : ∀ a b, inc a b → inc b a) (γ : P) (t : Finset P)
    (hγ : γ ∉ t) :
    IsCompatibleFamily inc (insert γ t) ↔ IsCompatibleFamily inc t ∧ ∀ η ∈ t, ¬ inc η γ := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab, ?_⟩
    intro η hη
    have hne : η ≠ γ := fun e => hγ (e ▸ hη)
    exact h η (Finset.mem_insert_of_mem hη) γ (Finset.mem_insert_self γ t) hne
  · rintro ⟨h1, h2⟩ a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact fun hi => h2 b hb (hsymm _ _ hi)
    · exact h2 a ha
    · exact h1 a ha b hb hab

/-- The deletion recursion `Ξ(Λ) = Ξ(Λ \ γ) + w_γ Ξ(Λ \ N[γ])`. -/
theorem Zs_rec (inc : P → P → Prop) [DecidableRel inc] (hsymm : ∀ a b, inc a b → inc b a)
    (hrefl : ∀ a, inc a a) (w : P → F2Vec M → ℂ) (Λ : Finset P) (γ : P) (hγ : γ ∈ Λ) (x : F2Vec M) :
    Zs inc w Λ x = Zs inc w (Λ.erase γ) x + w γ x * Zs inc w (Λ.filter (fun η => ¬ inc η γ)) x := by
  classical
  obtain ⟨Λ', hγ', rfl⟩ : ∃ Λ', γ ∉ Λ' ∧ Λ = insert γ Λ' :=
    ⟨Λ.erase γ, Finset.notMem_erase γ Λ, (Finset.insert_erase hγ).symm⟩
  rw [Finset.erase_insert hγ']
  have hS : (insert γ Λ').filter (fun η => ¬ inc η γ) = Λ'.filter (fun η => ¬ inc η γ) := by
    rw [Finset.filter_insert, if_neg (fun h => h (hrefl γ))]
  rw [hS]
  unfold Zs
  rw [Finset.sum_powerset_insert hγ']
  congr 1
  have hsub : (Λ'.filter (fun η => ¬ inc η γ)).powerset ⊆ Λ'.powerset :=
    Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  have hzero : ∀ t ∈ Λ'.powerset, t ∉ (Λ'.filter (fun η => ¬ inc η γ)).powerset →
      (if IsCompatibleFamily inc (insert γ t) then ∏ η ∈ insert γ t, w η x else 0) = 0 := by
    intro t ht hnot
    rw [Finset.mem_powerset] at ht hnot
    have hγt : γ ∉ t := fun h => hγ' (ht h)
    have : ¬ IsCompatibleFamily inc (insert γ t) := by
      intro h
      apply hnot
      intro η hη
      exact Finset.mem_filter.mpr ⟨ht hη, ((compat_insert inc hsymm γ t hγt).1 h).2 η hη⟩
    rw [if_neg this]
  rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_powerset] at ht
  have hγt : γ ∉ t := fun h => hγ' (Finset.mem_filter.mp (ht h)).1
  rw [Finset.prod_insert hγt]
  by_cases hc : IsCompatibleFamily inc t
  · have : IsCompatibleFamily inc (insert γ t) :=
      (compat_insert inc hsymm γ t hγt).2 ⟨hc, fun η hη => (Finset.mem_filter.mp (ht hη)).2⟩
    rw [if_pos this, if_pos hc]
  · have : ¬ IsCompatibleFamily inc (insert γ t) := fun h => hc ((compat_insert inc hsymm γ t hγt).1 h).1
    rw [if_neg this, if_neg hc, mul_zero]

/-- Removing a set `S` of polymers one at a time costs at most `∏_{η ∈ S} K η`. -/
theorem remove_of (inc : P → P → Prop) (w : P → F2Vec M → ℂ) (K : P → ℝ) (hK : ∀ γ, 1 ≤ K γ)
    (Λ' : Finset P)
    (hD : ∀ T ⊆ Λ', (∀ x, Zs inc w T x ≠ 0) ∧
      ∀ γ ∈ T, fourierOneNorm (fun x => Zs inc w (T.erase γ) x / Zs inc w T x) ≤ K γ)
    (S : Finset P) :
    (∀ x, Zs inc w (Λ' \ S) x ≠ 0) ∧
      fourierOneNorm (fun x => Zs inc w (Λ' \ S) x / Zs inc w Λ' x) ≤ ∏ η ∈ S, K η := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sdiff_empty]
    have hnz := (hD Λ' subset_rfl).1
    refine ⟨hnz, ?_⟩
    have : (fun x => Zs inc w Λ' x / Zs inc w Λ' x) = fun _ => (1 : ℂ) := by
      funext x; exact div_self (hnz x)
    rw [this, P9.fnorm_one, Finset.prod_empty]
  | insert η S hηS ih =>
    rw [Finset.sdiff_insert]
    have hTsub : Λ' \ S ⊆ Λ' := Finset.sdiff_subset
    obtain ⟨hnzT, hratT⟩ := ih
    have hKη := hK η
    have hprod_nn : 0 ≤ ∏ η ∈ S, K η := Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hK i))
    rw [Finset.prod_insert hηS]
    by_cases hη : η ∈ Λ' \ S
    · have h1 := (hD (Λ' \ S) hTsub).2 η hη
      have hnz2 := (hD ((Λ' \ S).erase η) ((Finset.erase_subset η _).trans hTsub)).1
      refine ⟨hnz2, ?_⟩
      have hfun : (fun x => Zs inc w ((Λ' \ S).erase η) x / Zs inc w Λ' x) =
          fun x => (Zs inc w ((Λ' \ S).erase η) x / Zs inc w (Λ' \ S) x) *
            (Zs inc w (Λ' \ S) x / Zs inc w Λ' x) := by
        funext x; rw [div_mul_div_cancel₀ (hnzT x)]
      rw [hfun]
      refine (P9.fnorm_mul_le' _ _).trans ?_
      exact mul_le_mul h1 hratT (P9.fnorm_nonneg _) (le_trans zero_le_one hKη)
    · rw [Finset.erase_eq_of_notMem hη]
      refine ⟨hnzT, hratT.trans ?_⟩
      nlinarith

/-- Dobrushin-type induction: under the condition `W_γ ∏_{η ≁ γ} K_η ≤ K_γ - 1` every restricted
partition function is invertible and deleting one polymer `γ` changes it by a factor of Wiener
norm at most `K_γ`. -/
theorem dob (inc : P → P → Prop) [DecidableRel inc] (hsymm : ∀ a b, inc a b → inc b a)
    (hrefl : ∀ a, inc a a) (w : P → F2Vec M → ℂ) (W K : P → ℝ) (hK : ∀ γ, 1 ≤ K γ)
    (hw : ∀ γ, fourierOneNorm (w γ) ≤ W γ)
    (hD : ∀ γ, W γ * ∏ η ∈ Finset.univ.filter (fun η => inc η γ), K η ≤ K γ - 1) (Λ : Finset P) :
    (∀ x, Zs inc w Λ x ≠ 0) ∧
      ∀ γ ∈ Λ, fourierOneNorm (fun x => Zs inc w (Λ.erase γ) x / Zs inc w Λ x) ≤ K γ := by
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
  have key : ∀ γ ∈ Λ, (∀ x, Zs inc w Λ x ≠ 0) ∧
      fourierOneNorm (fun x => Zs inc w (Λ.erase γ) x / Zs inc w Λ x) ≤ K γ := by
    intro γ hγ
    have hss : Λ.erase γ ⊂ Λ := Finset.erase_ssubset hγ
    have hsd : Λ.erase γ \ (Finset.univ.filter (fun η => inc η γ)).erase γ =
        Λ.filter (fun η => ¬ inc η γ) := by
      ext η
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, hmem⟩, hn⟩
        exact ⟨hmem, fun hi => hn ⟨hne, hi⟩⟩
      · rintro ⟨hmem, hn⟩
        exact ⟨⟨fun e => hn (e ▸ hrefl γ), hmem⟩, fun h => hn h.2⟩
    obtain ⟨_, hrat⟩ := remove_of inc w K hK (Λ.erase γ)
      (fun T hT => ih T (lt_of_le_of_lt hT hss)) ((Finset.univ.filter (fun η => inc η γ)).erase γ)
    have hnzΛ' := (ih (Λ.erase γ) hss).1
    rw [hsd] at hrat
    set S := (Finset.univ.filter (fun η => inc η γ)).erase γ with hSdef
    set h : F2Vec M → ℂ := fun x => w γ x *
      (Zs inc w (Λ.filter (fun η => ¬ inc η γ)) x / Zs inc w (Λ.erase γ) x) with hhdef
    have hprod : ∏ η ∈ Finset.univ.filter (fun η => inc η γ), K η = K γ * ∏ η ∈ S, K η :=
      (Finset.mul_prod_erase (Finset.univ.filter (fun η => inc η γ)) K
        (show γ ∈ Finset.univ.filter (fun η => inc η γ) from
          Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hrefl γ⟩)).symm
    have hW0 : 0 ≤ W γ := le_trans (P9.fnorm_nonneg _) (hw γ)
    have hSnn : 0 ≤ ∏ η ∈ S, K η := Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hK i))
    have hKpos : 0 < K γ := lt_of_lt_of_le zero_lt_one (hK γ)
    have hhn : fourierOneNorm h ≤ W γ * ∏ η ∈ S, K η :=
      (P9.fnorm_mul_le' _ _).trans (mul_le_mul (hw γ) hrat (P9.fnorm_nonneg _) hW0)
    have hD' := hD γ
    rw [hprod] at hD'
    have hhb : fourierOneNorm h ≤ 1 - (K γ)⁻¹ := by
      have : W γ * ∏ η ∈ S, K η ≤ 1 - (K γ)⁻¹ := by
        rw [show 1 - (K γ)⁻¹ = (K γ - 1) / K γ by field_simp, le_div_iff₀ hKpos]
        calc W γ * (∏ η ∈ S, K η) * K γ = W γ * (K γ * ∏ η ∈ S, K η) := by ring
          _ ≤ K γ - 1 := hD'
      linarith
    have hh1 : fourierOneNorm h < 1 := by
      have : 0 < (K γ)⁻¹ := inv_pos.mpr hKpos
      linarith
    obtain ⟨hne, hinv⟩ := P9.fnorm_inv_le h hh1
    have hrec : ∀ x, Zs inc w Λ x = Zs inc w (Λ.erase γ) x * (1 + h x) := by
      intro x
      rw [Zs_rec inc hsymm hrefl w Λ γ hγ x]
      simp only [hhdef]
      field_simp [hnzΛ' x]
    refine ⟨fun x => by rw [hrec x]; exact mul_ne_zero (hnzΛ' x) (hne x), ?_⟩
    have hfun : (fun x => Zs inc w (Λ.erase γ) x / Zs inc w Λ x) = fun x => (1 + h x)⁻¹ := by
      funext x
      rw [hrec x, div_mul_eq_div_div, div_self (hnzΛ' x)]
      exact one_div _
    rw [hfun]
    refine hinv.trans ?_
    have h1 : (K γ)⁻¹ ≤ 1 - fourierOneNorm h := by linarith
    calc (1 - fourierOneNorm h)⁻¹ ≤ ((K γ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hKpos) h1
      _ = K γ := inv_inv _
  refine ⟨?_, fun γ hγ => (key γ hγ).2⟩
  intro x
  rcases Finset.eq_empty_or_nonempty Λ with h0 | ⟨γ, hγ⟩
  · rw [h0, Zs_empty]; exact one_ne_zero
  · exact (key γ hγ).1 x

/-- Changing the activities on a set `B` of polymers multiplies the partition function by a
factor `R` with `‖R - 1‖_A ≤ exp(Σ_{γ ∈ B} ‖w'_γ - w_γ‖_A ∏_{η ≁ γ} K_η) - 1`. -/
theorem interp (inc : P → P → Prop) [DecidableRel inc] (hsymm : ∀ a b, inc a b → inc b a)
    (hrefl : ∀ a, inc a a) (w w' : P → F2Vec M → ℂ) (W K : P → ℝ) (hK : ∀ γ, 1 ≤ K γ)
    (hw : ∀ γ, fourierOneNorm (w γ) ≤ W γ) (hw' : ∀ γ, fourierOneNorm (w' γ) ≤ W γ)
    (hD : ∀ γ, W γ * ∏ η ∈ Finset.univ.filter (fun η => inc η γ), K η ≤ K γ - 1)
    (B : Finset P) (hB : ∀ γ ∉ B, w' γ = w γ) :
    (∀ x, Zs inc w Finset.univ x ≠ 0) ∧
    fourierOneNorm (fun x => Zs inc w' Finset.univ x / Zs inc w Finset.univ x - 1) ≤
      Real.exp (∑ γ ∈ B, fourierOneNorm (w' γ - w γ) *
        ∏ η ∈ Finset.univ.filter (fun η => inc η γ), K η) - 1 := by
  have hnz := (dob inc hsymm hrefl w W K hK hw hD Finset.univ).1
  refine ⟨hnz, ?_⟩
  set a : P → ℝ := fun γ => fourierOneNorm (w' γ - w γ) *
    ∏ η ∈ Finset.univ.filter (fun η => inc η γ), K η with hadef
  let mix : Finset P → P → F2Vec M → ℂ := fun S γ => if γ ∈ S then w' γ else w γ
  have hmix_w : ∀ S γ, fourierOneNorm (mix S γ) ≤ W γ := by
    intro S γ; simp only [mix]; split_ifs
    · exact hw' γ
    · exact hw γ
  have hmain : ∀ S : Finset P, fourierOneNorm (fun x => Zs inc (mix S) Finset.univ x /
      Zs inc w Finset.univ x - 1) ≤ Real.exp (∑ γ ∈ S, a γ) - 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hm : mix ∅ = w := by funext γ; simp [mix]
      rw [hm]
      have : (fun x => Zs inc w Finset.univ x / Zs inc w Finset.univ x - 1) = fun _ => (0 : ℂ) := by
        funext x; rw [div_self (hnz x), sub_self]
      rw [this, Finset.sum_empty, Real.exp_zero, sub_self]
      unfold fourierOneNorm CoherentZThreshold.fourier; simp
    | insert γ S hγS ih =>
      have hvv : ∀ η, η ≠ γ → mix (insert γ S) η = mix S η := by
        intro η hη; simp only [mix, Finset.mem_insert, hη, false_or]
      have hv'γ : mix (insert γ S) γ = w' γ := by simp [mix]
      have hvγ : mix S γ = w γ := by simp [mix, hγS]
      have hDv := dob inc hsymm hrefl (mix S) W K hK (hmix_w S) hD
      have hnzv := (hDv Finset.univ).1
      have hsd : Finset.univ \ Finset.univ.filter (fun η => inc η γ) =
          Finset.univ.filter (fun η => ¬ inc η γ) := by
        ext η; simp
      obtain ⟨_, hrat⟩ := remove_of inc (mix S) K hK Finset.univ (fun T _ => hDv T)
        (Finset.univ.filter (fun η => inc η γ))
      rw [hsd] at hrat
      have hrec : ∀ x, Zs inc (mix (insert γ S)) Finset.univ x = Zs inc (mix S) Finset.univ x +
          (w' γ x - w γ x) * Zs inc (mix S) (Finset.univ.filter (fun η => ¬ inc η γ)) x := by
        intro x
        rw [Zs_rec inc hsymm hrefl (mix (insert γ S)) Finset.univ γ (Finset.mem_univ γ) x,
          Zs_rec inc hsymm hrefl (mix S) Finset.univ γ (Finset.mem_univ γ) x]
        have e1 : Zs inc (mix (insert γ S)) (Finset.univ.erase γ) x = Zs inc (mix S) (Finset.univ.erase γ) x :=
          Zs_congr inc _ _ (Finset.univ.erase γ) (fun η hη => hvv η (Finset.ne_of_mem_erase hη)) x
        have e2 : Zs inc (mix (insert γ S)) (Finset.univ.filter (fun η => ¬ inc η γ)) x =
            Zs inc (mix S) (Finset.univ.filter (fun η => ¬ inc η γ)) x := by
          refine Zs_congr inc _ _ (Finset.univ.filter (fun η => ¬ inc η γ)) (fun η hη => hvv η ?_) x
          intro e
          have hn : ¬ inc η γ := (Finset.mem_filter.mp hη).2
          exact hn (e ▸ hrefl γ)
        rw [e1, e2, hv'γ, hvγ]; ring
      set h : F2Vec M → ℂ := fun x => (w' γ x - w γ x) *
        (Zs inc (mix S) (Finset.univ.filter (fun η => ¬ inc η γ)) x / Zs inc (mix S) Finset.univ x)
        with hhdef
      have hhn : fourierOneNorm h ≤ a γ := by
        refine (P9.fnorm_mul_le' (fun x => w' γ x - w γ x) _).trans ?_
        simp only [hadef]
        exact mul_le_mul_of_nonneg_left hrat (P9.fnorm_nonneg _)
      set R : F2Vec M → ℂ := fun x => Zs inc (mix S) Finset.univ x / Zs inc w Finset.univ x with hRdef
      have hfun : (fun x => Zs inc (mix (insert γ S)) Finset.univ x / Zs inc w Finset.univ x - 1) =
          (fun x => R x - 1) + R * h := by
        funext x
        simp only [Pi.add_apply, Pi.mul_apply, hRdef, hhdef]
        rw [hrec x]
        field_simp [hnz x, hnzv x]
        ring
      rw [hfun]
      have hR1 : fourierOneNorm (fun x => R x - 1) ≤ Real.exp (∑ γ ∈ S, a γ) - 1 := ih
      have hR : fourierOneNorm R ≤ Real.exp (∑ γ ∈ S, a γ) := by
        have : R = (fun x => R x - 1) + (fun _ => (1 : ℂ)) := by funext x; simp
        rw [this]
        refine (P9.fnorm_add_le _ _).trans ?_
        rw [P9.fnorm_one]; linarith
      have ha0 : 0 ≤ a γ := le_trans (P9.fnorm_nonneg _) hhn
      have hE0 : 0 ≤ Real.exp (∑ γ ∈ S, a γ) := (Real.exp_pos _).le
      have hsplit : fourierOneNorm ((fun x => R x - 1) + R * h) ≤
          fourierOneNorm (fun x => R x - 1) + fourierOneNorm R * fourierOneNorm h := by
        have := P9.fnorm_add_le (fun x => R x - 1) (R * h)
        have := P9.fnorm_mul_le R h
        linarith
      calc fourierOneNorm ((fun x => R x - 1) + R * h)
          ≤ fourierOneNorm (fun x => R x - 1) + fourierOneNorm R * fourierOneNorm h := hsplit
        _ ≤ (Real.exp (∑ γ ∈ S, a γ) - 1) + Real.exp (∑ γ ∈ S, a γ) * a γ := by
            apply add_le_add hR1
            exact mul_le_mul hR hhn (P9.fnorm_nonneg _) hE0
        _ ≤ Real.exp (∑ γ ∈ S, a γ) * Real.exp (a γ) - 1 := by
            have := Real.add_one_le_exp (a γ)
            nlinarith
        _ = Real.exp (∑ η ∈ insert γ S, a η) - 1 := by
            rw [Finset.sum_insert hγS, Real.exp_add]; ring
  have hmB : mix B = w' := by
    funext γ; simp only [mix]; split_ifs with h
    · rfl
    · exact (hB γ h).symm
  have := hmain B
  rw [hmB] at this
  exact this

end Dob

open P9 Dob E133 in
/-- The key estimate: `Ξ_{α|µ}` is invertible and `‖Ξ_{α'|µ}/Ξ_{α|µ} - 1‖_A ≤ e^{C₀ n e^{-b d_Z}} - 1`. -/
theorem ratio_bound {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ)
    (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ)
    (b : ℝ) (hb : 0 < b) (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) (α α' μ : F2Vec k) :
    (∀ x, Xi C θ α μ x ≠ 0) ∧
    fourierOneNorm (fun x => Xi C θ α' μ x / Xi C θ α μ x - 1) ≤
      Real.exp (2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) *
        ((n : ℝ) * Real.exp (-b * (C.dZ : ℝ)))) - 1 := by
  have hL8 := (lemma_8 C θ hθ Δ hΔ hdeg b hb).2 h128
  have h118 := eq_118_119 C θ hθ
  have h116 := (eq_116 C θ hθ).2.2
  have hδ0 : 0 ≤ deltaMax θ := by
    unfold deltaMax; exact Real.iSup_nonneg (fun j => abs_nonneg _)
  let w : Polymer C.HX → F2Vec mX → ℂ := fun γ => activity C θ α μ γ.1
  let w' : Polymer C.HX → F2Vec mX → ℂ := fun γ => activity C θ α' μ γ.1
  let W : Polymer C.HX → ℝ := fun γ => deltaMax θ ^ γ.1.card
  let K : Polymer C.HX → ℝ := fun γ => 1 + zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ)
  have hz0 : ∀ γ : Polymer C.HX, 0 ≤ zMaj θ b γ.1 := fun γ => by unfold zMaj; positivity
  have hK : ∀ γ, 1 ≤ K γ := by
    intro γ
    have h1 := hz0 γ
    have h2 := Real.exp_pos (γ.1.card : ℝ)
    have : 0 ≤ zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) := mul_nonneg h1 h2.le
    simp only [K]; linarith
  have hw : ∀ γ, fourierOneNorm (w γ) ≤ W γ := fun γ =>
    ((h118.2 α μ γ.1).1).trans ((h118.2 α μ γ.1).2)
  have hw' : ∀ γ, fourierOneNorm (w' γ) ≤ W γ := fun γ =>
    ((h118.2 α' μ γ.1).1).trans ((h118.2 α' μ γ.1).2)
  have hprodK : ∀ γ : Polymer C.HX,
      ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η ≤ Real.exp (γ.1.card : ℝ) := by
    intro γ
    calc ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η
        ≤ ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ),
            Real.exp (zMaj θ b η.1 * Real.exp (η.1.card : ℝ)) := by
          apply Finset.prod_le_prod
          · intro η _; exact le_trans zero_le_one (hK η)
          · intro η _
            have := Real.add_one_le_exp (zMaj θ b η.1 * Real.exp (η.1.card : ℝ))
            simp only [K]; linarith
      _ = Real.exp (∑ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ),
            zMaj θ b η.1 * Real.exp (η.1.card : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (γ.1.card : ℝ) := Real.exp_le_exp.mpr (hL8.1 γ)
  have hWz : ∀ γ : Polymer C.HX, W γ ≤ zMaj θ b γ.1 := by
    intro γ
    simp only [W]; unfold zMaj
    apply pow_le_pow_left₀ hδ0
    have : 1 ≤ Real.exp b := Real.one_le_exp hb.le
    nlinarith
  have hD : ∀ γ, W γ * ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η ≤ K γ - 1 := by
    intro γ
    have hP0 : 0 ≤ ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η :=
      Finset.prod_nonneg (fun η _ => le_trans zero_le_one (hK η))
    calc W γ * ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η
        ≤ zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) := mul_le_mul (hWz γ) (hprodK γ) hP0 (hz0 γ)
      _ = K γ - 1 := by simp only [K]; ring
  set B := Finset.univ.filter (fun γ : Polymer C.HX => C.dZ ≤ γ.1.card) with hBdef
  have hB : ∀ γ ∉ B, w' γ = w γ := by
    intro γ hγ
    have hsmall : γ.1.card < C.dZ := by
      by_contra hc
      push Not at hc
      exact hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    funext x
    exact act_indep C θ α α' μ γ.1 γ.2.2.2 hsmall x
  obtain ⟨hnz, hmain⟩ := interp (Incompatible C.HX) (inc_symm C.HX) (inc_refl C.HX) w w' W K hK
    hw hw' hD B hB
  have hXi : ∀ β : F2Vec k, ∀ x, Xi C θ β μ x =
      Zs (Incompatible C.HX) (fun γ => activity C θ β μ γ.1) Finset.univ x := by
    intro β x
    rw [h116 β μ x]
    unfold polymerPartition RandKSATSample.Main.partitionFn Zs
    rw [Finset.powerset_univ, Finset.sum_filter]
  refine ⟨fun x => by rw [hXi α x]; exact hnz x, ?_⟩
  have hfun : (fun x => Xi C θ α' μ x / Xi C θ α μ x - 1) =
      fun x => Zs (Incompatible C.HX) w' Finset.univ x / Zs (Incompatible C.HX) w Finset.univ x - 1 := by
    funext x; rw [hXi α' x, hXi α x]
  rw [hfun]
  refine hmain.trans ?_
  have hsum : ∑ γ ∈ B, fourierOneNorm (w' γ - w γ) *
        ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η ≤
      2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) * ((n : ℝ) * Real.exp (-b * (C.dZ : ℝ))) := by
    have hterm : ∀ γ ∈ B, fourierOneNorm (w' γ - w γ) *
          ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η ≤
        2 * Real.exp (-b * (C.dZ : ℝ)) * (zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ)) := by
      intro γ hγB
      have hc : C.dZ ≤ γ.1.card := (Finset.mem_filter.mp hγB).2
      have h1 : fourierOneNorm (w' γ - w γ) ≤ 2 * W γ := by
        have := fnorm_sub_le (w' γ) (w γ)
        linarith [hw γ, hw' γ]
      have h2 : W γ ≤ Real.exp (-b * (C.dZ : ℝ)) * zMaj θ b γ.1 := by
        simp only [W]; unfold zMaj
        rw [mul_pow, ← Real.exp_nat_mul]
        have e : Real.exp (-b * (C.dZ : ℝ)) * (deltaMax θ ^ γ.1.card * Real.exp ((γ.1.card : ℝ) * b)) =
            deltaMax θ ^ γ.1.card * Real.exp (b * ((γ.1.card : ℝ) - C.dZ)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
        rw [e]
        have h3 : 1 ≤ Real.exp (b * ((γ.1.card : ℝ) - C.dZ)) := by
          apply Real.one_le_exp
          have : (C.dZ : ℝ) ≤ γ.1.card := by exact_mod_cast hc
          nlinarith
        have : 0 ≤ deltaMax θ ^ γ.1.card := pow_nonneg hδ0 _
        nlinarith
      have hP0 : 0 ≤ ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η :=
        Finset.prod_nonneg (fun η _ => le_trans zero_le_one (hK η))
      have hW0 : 0 ≤ W γ := by simp only [W]; positivity
      calc fourierOneNorm (w' γ - w γ) * ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η
          ≤ (2 * W γ) * Real.exp (γ.1.card : ℝ) := mul_le_mul h1 (hprodK γ) hP0 (by positivity)
        _ ≤ (2 * (Real.exp (-b * (C.dZ : ℝ)) * zMaj θ b γ.1)) * Real.exp (γ.1.card : ℝ) := by
            gcongr
        _ = 2 * Real.exp (-b * (C.dZ : ℝ)) * (zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ)) := by ring
    have hnn : ∀ γ : Polymer C.HX, 0 ≤ zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) :=
      fun γ => mul_nonneg (hz0 γ) (Real.exp_pos _).le
    calc ∑ γ ∈ B, fourierOneNorm (w' γ - w γ) *
          ∏ η ∈ Finset.univ.filter (fun η => Incompatible C.HX η γ), K η
        ≤ ∑ γ ∈ B, 2 * Real.exp (-b * (C.dZ : ℝ)) * (zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.exp (-b * (C.dZ : ℝ)) * ∑ γ ∈ B, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp (-b * (C.dZ : ℝ)) * ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun γ _ _ => hnn γ))
            (by positivity)
      _ ≤ 2 * Real.exp (-b * (C.dZ : ℝ)) * ((n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b))) := by
          gcongr; exact hL8.2
      _ = 2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) * ((n : ℝ) * Real.exp (-b * (C.dZ : ℝ))) := by
          ring
  linarith [Real.exp_le_exp.mpr hsum]

open P9 in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    ∀ α μ : F2Vec k,
      fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) ≤
        (1 - ((2 : ℝ) ^ k)⁻¹) *
          max (Real.exp (2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) - 1) 2 *
            (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by
  classical
  intro α μ
  have hdm0 : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  have hx0 : 0 ≤ xb θ b := by unfold xb; positivity
  have hD : 0 < (Real.exp 1 + 1) * Δ + 1 := by have := Real.exp_pos 1; positivity
  have hx1 : xb θ b * ((Real.exp 1 + 1) * Δ + 1) < 1 := by rw [← lt_div_iff₀ hD]; exact h128
  have hden : 0 < 1 - Real.exp 1 * Δ * xb θ b := by
    have : Real.exp 1 * Δ * xb θ b ≤ xb θ b * ((Real.exp 1 + 1) * Δ + 1) := by
      nlinarith [Real.exp_pos 1]
    linarith
  set c := 2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  set s := (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  set M := max (Real.exp c - 1) 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMe : Real.exp c - 1 ≤ M := le_max_left _ _
  set g : F2Vec k → (F2Vec mX → ℂ) := fun α' => gConv C θ α' (α' + μ) with hgdef
  have hgx : ∀ α' (y : F2Vec mX), g α' y = (Cmu C θ μ y : ℂ) * Xi C θ α' μ y := by
    intro α' y
    simp only [hgdef]
    rw [lemma_5 C θ hθ α' (α' + μ) y]
    have hμ : α' + (α' + μ) = μ := by
      funext i; simp only [Pi.add_apply]
      have h2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
      exact h2 _ _
    rw [hμ]
  -- the per-term bound
  have hterm : ∀ α', fourierOneNorm (g α - g α') ≤ if α' = α then 0 else M * s := by
    intro α'
    by_cases hα : α' = α
    · rw [if_pos hα, hα, sub_self]
      unfold fourierOneNorm CoherentZThreshold.fourier
      simp
    · rw [if_neg hα]
      have hb1 : fourierOneNorm (g α - g α') ≤ 2 := by
        have h1 := (eq_101_102 C θ hθ).2 α (α + μ)
        have h2 := (eq_101_102 C θ hθ).2 α' (α' + μ)
        have := fnorm_sub_le (g α) (g α')
        simp only [hgdef] at this ⊢
        linarith
      have hb2 : fourierOneNorm (g α - g α') ≤ Real.exp (c * s) - 1 := by
        obtain ⟨hnz, hR⟩ := ratio_bound C θ hθ Δ hΔ hdeg b hb h128 α α' μ
        set R : F2Vec mX → ℂ := fun y => Xi C θ α' μ y / Xi C θ α μ y - 1 with hRdef
        have hfun : g α - g α' = (-1 : ℂ) • (g α * R) := by
          funext y
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hgx, hRdef]
          field_simp [hnz y]
          ring
        rw [hfun, fnorm_smul, norm_neg, norm_one, one_mul]
        have h1 := (eq_101_102 C θ hθ).2 α (α + μ)
        calc fourierOneNorm (g α * R) ≤ fourierOneNorm (g α) * fourierOneNorm R := fnorm_mul_le _ _
          _ ≤ 1 * (Real.exp (c * s) - 1) := by
              apply mul_le_mul h1 hR (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by norm_num)
          _ = Real.exp (c * s) - 1 := one_mul _
      by_cases hs1 : s ≤ 1
      · -- convexity
        have hconv : Real.exp (c * s) ≤ s * Real.exp c + (1 - s) * Real.exp 0 := by
          have := convexOn_exp.2 (Set.mem_univ c) (Set.mem_univ 0) hs0 (by linarith : 0 ≤ 1 - s)
            (by ring : s + (1 - s) = 1)
          simp only [smul_eq_mul, mul_zero, add_zero] at this
          rw [mul_comm] at this
          exact this
        rw [Real.exp_zero] at hconv
        have : Real.exp (c * s) - 1 ≤ M * s := by nlinarith
        linarith
      · push Not at hs1
        nlinarith
  have hsplit : gConv C θ α (α + μ) - gAve C θ μ = ((2 : ℂ) ^ k)⁻¹ • ∑ α' : F2Vec k, (g α - g α') := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hgdef]
    unfold gAve
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsplit, fnorm_smul]
  have hcount : ∑ α' : F2Vec k, (if α' = α then (0 : ℝ) else M * s) = ((2 : ℝ) ^ k - 1) * (M * s) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter (fun α' : F2Vec k => ¬α' = α)) = Finset.univ.erase α := by
      ext a; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    ring
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc ‖((2 : ℂ) ^ k)⁻¹‖ * fourierOneNorm (∑ α' : F2Vec k, (g α - g α'))
      ≤ ‖((2 : ℂ) ^ k)⁻¹‖ * ∑ α' : F2Vec k, fourierOneNorm (g α - g α') :=
        mul_le_mul_of_nonneg_left (fnorm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖((2 : ℂ) ^ k)⁻¹‖ * ∑ α' : F2Vec k, (if α' = α then (0 : ℝ) else M * s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun α' _ => hterm α')) (norm_nonneg _)
    _ = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k - 1) * (M * s)) := by
        rw [hcount, norm_inv, norm_pow, Complex.norm_ofNat]
    _ = (1 - ((2 : ℝ) ^ k)⁻¹) * M * s := by field_simp
    _ = (1 - ((2 : ℝ) ^ k)⁻¹) * M * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by rw [hsdef]; ring
