-- Prove2me | solution 1 for Lyu2026GHZDepth.lemma4_decomp
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:42:13.058108+00:00
-- url     : https://prove2.me/submissions/26cbe4b8-3d38-4df3-be7f-e9720c2db4d3

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

open Finset

namespace Lyu2026GHZDepth

/-- fourth roots of unity -/
noncomputable def zeta (a : ZMod 4) : ℂ := (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) a

lemma zeta_add (a b : ZMod 4) : zeta (a + b) = zeta a * zeta b := by
  fin_cases a <;> fin_cases b <;> simp [zeta] <;> try rfl

lemma zeta_zero : zeta 0 = 1 := by simp [zeta]

lemma zeta_neg (a : ZMod 4) : zeta (-a) = star (zeta a) := by
  fin_cases a <;> simp [zeta] <;> try rfl

lemma zeta_ne_one (a : ZMod 4) (h : a ≠ 0) : zeta a ≠ 1 := by
  fin_cases a
  · exact absurd rfl h
  all_goals simp [zeta, Complex.ext_iff] <;> norm_num

lemma zeta_norm (a : ZMod 4) : ‖zeta a‖ = 1 := by
  fin_cases a <;> simp [zeta]

lemma zeta_sum {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    zeta (∑ a ∈ s, f a) = ∏ a ∈ s, zeta (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeta_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zeta_add, ih]

/-- character sum vanishes for non-constant coefficient -/
lemma char_sum_zero {α : Type*} [DecidableEq α] [Fintype α] (P : Finset α) (c : α → ZMod 4)
    {i j : α} (hi : i ∈ P) (hj : j ∈ P) (hij : c i ≠ c j) :
    ∑ θ ∈ (univ : Finset (α → ZMod 4)).filter (fun θ => ∑ B ∈ P, θ B = 0),
      zeta (∑ B ∈ P, c B * θ B) = 0 := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  set S := ∑ θ ∈ (univ : Finset (α → ZMod 4)).filter (fun θ => ∑ B ∈ P, θ B = 0),
      zeta (∑ B ∈ P, c B * θ B) with hS
  let δ : α → ZMod 4 := Pi.single i 1 - Pi.single j 1
  have hδsum : ∑ B ∈ P, δ B = 0 := by
    simp only [δ, Pi.sub_apply, sum_sub_distrib]
    rw [sum_eq_single i, sum_eq_single j]
    · simp [Pi.single_apply, hne, hne.symm]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hj h
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hi h
  have hδc : ∑ B ∈ P, c B * δ B = c i - c j := by
    simp only [δ, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [sum_eq_single i, sum_eq_single j]
    · simp [Pi.single_apply, hne, hne.symm]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hj h
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hi h
  have h2 : S = zeta (c i - c j) * S := by
    rw [hS, mul_sum]
    refine sum_nbij' (fun θ => θ - δ) (fun θ => θ + δ) ?_ ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      simp only [Pi.sub_apply]; rw [sum_sub_distrib, hθ, hδsum, sub_zero]
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      simp only [Pi.add_apply]; rw [sum_add_distrib, hθ, hδsum, add_zero]
    · intro θ _; simp
    · intro θ _; simp
    · intro θ _
      have : ∑ B ∈ P, c B * (θ - δ) B = ∑ B ∈ P, c B * θ B - (c i - c j) := by
        rw [← hδc, ← sum_sub_distrib]
        refine sum_congr rfl fun B _ => by simp [mul_sub]
      rw [this, ← zeta_add]; simp
  have hz : zeta (c i - c j) ≠ 1 := zeta_ne_one _ (sub_ne_zero.mpr hij)
  have : (1 - zeta (c i - c j)) * S = 0 := by rw [sub_mul, one_mul, ← h2, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hz
  · exact h


section states

variable {N : ℕ}

open Classical in
noncomputable def phi0 (θ : ZMod 4) (B : Finset (Fin N)) (b : B → Bool) : ℂ :=
  if (∀ i, b i = false) then 1 else if (∀ i, b i = true) then zeta θ else 0

noncomputable def psi0 (π : QPartition N) (θ : Finset (Fin N) → ZMod 4) (z : Str N) : ℂ :=
  ∏ B ∈ π.parts, phi0 (θ B) B (fun i => z i)

/-- `z` is all-ones on `B` -/
def Tb (z : Str N) (B : Finset (Fin N)) : Prop := ∀ i ∈ B, z i = true

open Classical in
lemma phi_eval {B : Finset (Fin N)} (hB : B.Nonempty) {z : Str N}
    (hc : ∀ i ∈ B, ∀ j ∈ B, z i = z j) (θ : ZMod 4) :
    phi0 θ B (fun i => z i) = if Tb z B then zeta θ else 1 := by
  obtain ⟨i0, hi0⟩ := hB
  by_cases h : z i0 = true
  · have hT : Tb z B := fun i hi => by rw [hc i hi i0 hi0]; exact h
    have hnf : ¬ ∀ i : B, z i = false := fun H => by have := H ⟨i0, hi0⟩; simp [h] at this
    simp only [phi0, hnf, if_false, if_pos hT]
    rw [if_pos]; exact fun i => hT i i.2
  · have hf : z i0 = false := by simpa using h
    have hT : ¬ Tb z B := fun H => h (H i0 hi0)
    have hall : ∀ i : B, z i = false := fun i => by rw [hc i i.2 i0 hi0]; exact hf
    simp [phi0, hall, hT]

open Classical in
lemma phi_zero {B : Finset (Fin N)} {z : Str N}
    (hc : ¬ ∀ i ∈ B, ∀ j ∈ B, z i = z j) (θ : ZMod 4) :
    phi0 θ B (fun i => z i) = 0 := by
  push_neg at hc
  obtain ⟨i, hi, j, hj, hij⟩ := hc
  have h1 : ¬ ∀ k : B, z k = false := fun H => by
    have a := H ⟨i, hi⟩; have b := H ⟨j, hj⟩; simp at a b; exact hij (by rw [a, b])
  have h2 : ¬ ∀ k : B, z k = true := fun H => by
    have a := H ⟨i, hi⟩; have b := H ⟨j, hj⟩; simp at a b; exact hij (by rw [a, b])
  unfold phi0
  rw [if_neg h1, if_neg h2]

lemma psi0_of_not_bc (π : QPartition N) (θ) {z : Str N} (h : ¬ BlockConst π z) :
    psi0 π θ z = 0 := by
  unfold BlockConst at h
  push_neg at h
  obtain ⟨B, hB, hnc⟩ := h
  unfold psi0
  refine prod_eq_zero hB (phi_zero ?_ _)
  push_neg; exact hnc

open Classical in
lemma psi0_of_bc (π : QPartition N) (θ) {z : Str N} (h : BlockConst π z) :
    psi0 π θ z = ∏ B ∈ π.parts, (if Tb z B then zeta (θ B) else 1) := by
  unfold psi0
  refine prod_congr rfl fun B hB => ?_
  exact phi_eval (π.nonempty_of_mem_parts hB) (h B hB) _

open Classical in
/-- coefficient vector -/
noncomputable def cc (u v : Str N) (B : Finset (Fin N)) : ZMod 4 :=
  (if Tb u B then 1 else 0) - (if Tb v B then 1 else 0)

open Classical in
lemma psi0_mul_conj (π : QPartition N) (θ) {u v : Str N} (hu : BlockConst π u)
    (hv : BlockConst π v) :
    psi0 π θ u * star (psi0 π θ v) = zeta (∑ B ∈ π.parts, cc u v B * θ B) := by
  rw [psi0_of_bc π θ hu, psi0_of_bc π θ hv, star_prod, ← prod_mul_distrib, zeta_sum]
  refine prod_congr rfl fun B _ => ?_
  have h1 : zeta (θ B) * star (zeta (θ B)) = 1 := by
    rw [← zeta_neg, ← zeta_add]; simp [zeta_zero]
  have h1' : zeta (θ B) * (starRingEnd ℂ) (zeta (θ B)) = 1 := h1
  unfold cc
  by_cases a : Tb u B <;> by_cases b : Tb v B <;> simp [a, b, zeta_zero, h1', zeta_neg]

end states

section sums

variable {N : ℕ}

open Classical in
lemma ccval (a b : Prop) :
    (((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = 0 → (a ↔ b)) ∧
     ((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = 1 → a ∧ ¬ b) ∧
     ((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = -1 → ¬ a ∧ b)) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] <;> decide

lemma bc_zero (π : QPartition N) : BlockConst π (zeroStr N) := fun _ _ _ _ _ _ => rfl
lemma bc_one (π : QPartition N) : BlockConst π (oneStr N) := fun _ _ _ _ _ _ => rfl

lemma bc_part {π : QPartition N} {u : Str N} (hu : BlockConst π u) (i : Fin N) :
    u i = true ↔ Tb u (π.part i) := by
  have hi : i ∈ π.part i := π.mem_part (mem_univ i)
  have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
  constructor
  · intro h j hj; rw [hu _ hm j hj i hi]; exact h
  · intro h; exact h i hi

/-- the admissible phase vectors -/
def Theta (π : QPartition N) : Finset (Finset (Fin N) → ZMod 4) :=
  (univ : Finset (Finset (Fin N) → ZMod 4)).filter (fun θ => ∑ B ∈ π.parts, θ B = 0)

lemma Theta_card_pos (π : QPartition N) : 0 < (Theta π).card := by
  apply Finset.card_pos.mpr
  exact ⟨0, by simp [Theta]⟩

/-- the coherence pattern kept by the twirl -/
def Dcond (u v : Str N) : Prop :=
  u = v ∨ (u = oneStr N ∧ v = zeroStr N) ∨ (u = zeroStr N ∧ v = oneStr N)

lemma Tb_one {π : QPartition N} {B} (hB : B ∈ π.parts) : Tb (oneStr N) B := fun _ _ => rfl
lemma Tb_zero {π : QPartition N} {B} (hB : B ∈ π.parts) : ¬ Tb (zeroStr N) B := by
  intro h
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hB
  have := h i hi
  simp [zeroStr] at this

open Classical in
lemma D_of_const (hN : 0 < N) {π : QPartition N} {u v : Str N} (hu : BlockConst π u)
    (hv : BlockConst π v) (hcon : ∀ i ∈ π.parts, ∀ j ∈ π.parts, cc u v i = cc u v j) :
    Dcond u v := by
  have hB0 : π.part ⟨0, hN⟩ ∈ π.parts := π.part_mem.2 (mem_univ _)
  set B0 := π.part ⟨0, hN⟩
  have key := fun B (hB : B ∈ π.parts) => ccval (Tb u B) (Tb v B)
  by_cases a : Tb u B0 <;> by_cases b : Tb v B0
  · left
    have h0 : cc u v B0 = 0 := by simp [cc, a, b]
    funext i
    have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
    have := (key _ hm).1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)
    apply Bool.eq_iff_iff.mpr
    rw [bc_part hu, bc_part hv]; exact this
  · right; left
    have h0 : cc u v B0 = 1 := by simp [cc, a, b]
    constructor
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).1
      simpa [oneStr] using (bc_part hu i).2 this
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).2
      have h2 : ¬ v i = true := fun h => this ((bc_part hv i).1 h)
      simpa [zeroStr] using h2
  · right; right
    have h0 : cc u v B0 = -1 := by simp [cc, a, b]
    constructor
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.2 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).1
      have h2 : ¬ u i = true := fun h => this ((bc_part hu i).1 h)
      simpa [zeroStr] using h2
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.2 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).2
      simpa [oneStr] using (bc_part hv i).2 this
  · left
    have h0 : cc u v B0 = 0 := by simp [cc, a, b]
    funext i
    have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
    have := (key _ hm).1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)
    apply Bool.eq_iff_iff.mpr
    rw [bc_part hu, bc_part hv]; exact this

open Classical in
lemma sum_theta (hN : 0 < N) (π : QPartition N) {u v : Str N} (hu : BlockConst π u) (hv : BlockConst π v) :
    ∑ θ ∈ Theta π, psi0 π θ u * star (psi0 π θ v) =
      if Dcond u v then ((Theta π).card : ℂ) else 0 := by
  by_cases hD : Dcond u v
  · rw [if_pos hD, ← nsmul_one, ← Finset.sum_const]
    refine sum_congr rfl fun θ hθ => ?_
    have hs : ∑ B ∈ π.parts, θ B = 0 := by simpa [Theta] using hθ
    rw [psi0_mul_conj π θ hu hv]
    have : ∑ B ∈ π.parts, cc u v B * θ B = 0 := by
      rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h; simp [cc]
      · subst h1; subst h2
        have : ∀ B ∈ π.parts, cc (oneStr N) (zeroStr N) B * θ B = θ B := by
          intro B hB; simp [cc, Tb_one hB, Tb_zero hB]
        rw [sum_congr rfl this, hs]
      · subst h1; subst h2
        have : ∀ B ∈ π.parts, cc (zeroStr N) (oneStr N) B * θ B = - θ B := by
          intro B hB; simp [cc, Tb_one hB, Tb_zero hB]
        rw [sum_congr rfl this, sum_neg_distrib, hs, neg_zero]
    rw [this, zeta_zero]
  · rw [if_neg hD]
    have hex : ∃ i ∈ π.parts, ∃ j ∈ π.parts, cc u v i ≠ cc u v j := by
      by_contra hcon
      push_neg at hcon
      exact hD (D_of_const hN hu hv hcon)
    obtain ⟨i, hi, j, hj, hij⟩ := hex
    rw [← char_sum_zero π.parts (cc u v) hi hj hij]
    exact sum_congr rfl fun θ _ => psi0_mul_conj π θ hu hv

end sums

section mix

variable {N : ℕ}

open scoped Classical

lemma isKProducible_of_fintype {k : ℕ} {ι : Type} [Fintype ι] (w : ι → ℝ) (ψ : ι → Vec N)
    (π : ι → QPartition N) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hn : ∀ i, ∑ z, ‖ψ i z‖ ^ 2 = 1) (hb : ∀ i, ∀ B ∈ (π i).parts, B.card ≤ k)
    (hp : ∀ i, IsProductOver (π i) (ψ i)) {σ : Op N}
    (hσ : σ = ∑ i, ((w i : ℝ) : ℂ) • pureOp (ψ i)) : IsKProducible k σ := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => w (e j), fun j => ψ (e j), fun j => π (e j),
    fun j => hw _, ?_, fun j => hn _, fun j => hb _, fun j => hp _, ?_⟩
  · rw [← hs]; exact Equiv.sum_comp e w
  · rw [hσ]; exact (Equiv.sum_comp e (fun i => ((w i : ℝ) : ℂ) • pureOp (ψ i))).symm

open Classical in
noncomputable def nBC (π : QPartition N) : ℕ := (univ.filter (fun z : Str N => BlockConst π z)).card

open Classical in
lemma nBC_pos (π : QPartition N) : 0 < nBC π :=
  Finset.card_pos.mpr ⟨zeroStr N, by simp [bc_zero]⟩

noncomputable def sc (π : QPartition N) : ℝ := 1 / Real.sqrt (nBC π)

lemma sc_sq (π : QPartition N) : sc π ^ 2 * nBC π = 1 := by
  have h : (0 : ℝ) < nBC π := by exact_mod_cast nBC_pos π
  unfold sc
  rw [div_pow, Real.sq_sqrt h.le]; field_simp

noncomputable def psiS (π : QPartition N) (θ : Finset (Fin N) → ZMod 4) : Vec N :=
  fun z => ((sc π : ℝ) : ℂ) * psi0 π θ z

lemma norm_psi0 (π : QPartition N) (θ) (z : Str N) :
    ‖psi0 π θ z‖ ^ 2 = if BlockConst π z then 1 else 0 := by
  classical
  by_cases h : BlockConst π z
  · rw [if_pos h, psi0_of_bc π θ h, norm_prod]
    have : ∀ B ∈ π.parts, ‖(if Tb z B then zeta (θ B) else 1)‖ = 1 := by
      intro B _; split_ifs
      · exact zeta_norm _
      · simp
    rw [prod_congr rfl this]; simp
  · rw [if_neg h, psi0_of_not_bc π θ h]; simp

lemma psiS_norm (π : QPartition N) (θ) : ∑ z, ‖psiS π θ z‖ ^ 2 = 1 := by
  classical
  have : ∀ z, ‖psiS π θ z‖ ^ 2 = sc π ^ 2 * (if BlockConst π z then 1 else 0) := by
    intro z
    unfold psiS
    rw [norm_mul, mul_pow, norm_psi0]
    simp [abs_sq]
  simp_rw [this]
  rw [← mul_sum, sum_boole]
  rw [← sc_sq π]; unfold nBC; simp

lemma psiS_prod (hN : 0 < N) (π : QPartition N) (θ) : IsProductOver π (psiS π θ) := by
  classical
  have hB0 : π.part ⟨0, hN⟩ ∈ π.parts := π.part_mem.2 (mem_univ _)
  set B0 := π.part ⟨0, hN⟩
  refine ⟨fun B b => (if B = B0 then ((sc π : ℝ) : ℂ) else 1) * phi0 (θ B) B b, fun z => ?_⟩
  rw [prod_mul_distrib, prod_ite_eq' π.parts B0 (fun _ => ((sc π : ℝ) : ℂ)), if_pos hB0]
  rfl

/-- point mass -/
noncomputable def deltaS (z : Str N) : Vec N := fun u => if u = z then 1 else 0

lemma deltaS_norm (z : Str N) : ∑ u, ‖deltaS z u‖ ^ 2 = 1 := by
  have : ∀ u, ‖deltaS z u‖ ^ 2 = if u = z then 1 else 0 := by
    intro u; unfold deltaS; split_ifs <;> simp
  simp_rw [this]
  simp

lemma deltaS_prod (π : QPartition N) (z : Str N) : IsProductOver π (deltaS z) := by
  refine ⟨fun B b => if ∀ i, b i = z i then 1 else 0, fun u => ?_⟩
  rw [prod_boole]
  unfold deltaS
  have : (∀ B ∈ π.parts, ∀ i : B, u i = z i) ↔ u = z := by
    constructor
    · intro h
      funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      exact h _ hm ⟨i, π.mem_part (mem_univ i)⟩
    · intro h B _ i; rw [h]
  simp only [this]

end mix

section main

variable {N k : ℕ}

open scoped Classical

noncomputable def wK (π : QPartition N) (a : ℝ) (θ : Finset (Fin N) → ZMod 4) : ℝ :=
  if θ ∈ Theta π then a * nBC π / (Theta π).card else 0

lemma star_sc_mul (r : ℝ) (p : ℂ) : star (((r : ℝ) : ℂ) * p) = ((r : ℝ) : ℂ) * star p := by
  simp [star_mul']

lemma pi_term (hN : 0 < N) (π : QPartition N) (a : ℝ) (u v : Str N) :
    ∑ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) =
      ((if BlockConst π u ∧ BlockConst π v ∧ Dcond u v then a else 0 : ℝ) : ℂ) := by
  by_cases hb : BlockConst π u ∧ BlockConst π v
  · obtain ⟨hu, hv⟩ := hb
    have hcard : ((Theta π).card : ℂ) ≠ 0 := by
      exact_mod_cast (Theta_card_pos π).ne'
    have hterm : ∀ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) =
        if θ ∈ Theta π then
          (((a * nBC π / (Theta π).card * sc π ^ 2 : ℝ)) : ℂ) *
            (psi0 π θ u * star (psi0 π θ v)) else 0 := by
      intro θ
      unfold wK psiS
      split_ifs
      · rw [star_sc_mul]; push_cast; ring
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← mul_sum,
      sum_theta hN π hu hv]
    by_cases hD : Dcond u v
    · simp only [hD, and_self, if_true]
      have := sc_sq π
      push_cast
      field_simp
      have h2 : ((sc π : ℝ) : ℂ) ^ 2 * (nBC π : ℂ) = 1 := by exact_mod_cast this
      rw [if_pos ⟨hu, hv, trivial⟩]; linear_combination (a : ℂ) * h2
    · simp [hD]
  · have : ∀ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) = 0 := by
      intro θ
      unfold psiS
      by_cases hu : BlockConst π u
      · have hv : ¬ BlockConst π v := fun hv => hb ⟨hu, hv⟩
        simp [psi0_of_not_bc π θ hv]
      · simp [psi0_of_not_bc π θ hu]
    simp only [this, sum_const_zero]
    rw [if_neg]
    · simp
    · intro h; exact hb ⟨h.1, h.2.1⟩

end main

section main2

variable {N k : ℕ}

open scoped Classical

lemma sumK (f : QPartition N → ℝ) :
    ∑ π : {π : QPartition N // IsKPartition k π}, f π.1 =
      ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π), f π :=
  (Finset.sum_subtype ((univ : Finset (QPartition N)).filter (fun π => IsKPartition k π))
    (by simp) f).symm

lemma zero_ne_one (hN : 0 < N) : zeroStr N ≠ oneStr N := by
  intro h
  have := congrFun h ⟨0, hN⟩
  simp [zeroStr, oneStr] at this

lemma rho_entry (N : ℕ) (x : ℝ) (u v : Str N) :
    rhoWN N x u v =
      (((if (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N) then x / 2 else 0) +
        (if u = v then (1 - x) / 2 ^ N else 0) : ℝ) : ℂ) := by
  unfold rhoWN
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  unfold pureOp ghz
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  by_cases hu : u = zeroStr N ∨ u = oneStr N <;> by_cases hv : v = zeroStr N ∨ v = oneStr N <;>
    by_cases huv : u = v <;> simp [hu, hv, huv, h3, div_eq_mul_inv, mul_comm]

lemma diag_term (c : Str N → ℝ) (u v : Str N) :
    ∑ z, ((c z : ℝ) : ℂ) * (deltaS z u * star (deltaS z v)) =
      ((if u = v then c u else 0 : ℝ) : ℂ) := by
  by_cases huv : u = v
  · subst huv
    rw [sum_eq_single u]
    · simp [deltaS]
    · intro z _ hz; simp [deltaS, hz.symm]
    · simp
  · rw [if_neg huv]
    push_cast
    apply sum_eq_zero
    intro z _
    by_cases hz : u = z
    · subst hz; simp [deltaS]; intro h; exact absurd h.symm huv
    · simp [deltaS, hz]

end main2

section final

variable {N k : ℕ}

open scoped Classical

lemma bc_iff_cutIn (hN0 : 0 < N) (π : QPartition N) (z : Str N) :
    BlockConst π z ↔ CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) := by
  set A := (univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩) with hA
  have hmem : ∀ i, i ∈ A ↔ z i ≠ z ⟨0, hN0⟩ := fun i => by simp [hA]
  constructor
  · intro hc B hB
    obtain ⟨i0, hi0⟩ := π.nonempty_of_mem_parts hB
    by_cases hz : z i0 = z ⟨0, hN0⟩
    · right
      rw [Finset.disjoint_left]
      intro j hj hjA
      rw [hmem] at hjA
      exact hjA (by rw [hc B hB j hj i0 hi0]; exact hz)
    · left
      intro j hj
      rw [hmem]
      rw [hc B hB j hj i0 hi0]; exact hz
  · intro hc B hB i hi j hj
    rcases hc B hB with hsub | hdis
    · have h1 := (hmem i).1 (hsub hi)
      have h2 := (hmem j).1 (hsub hj)
      cases hzi : z i <;> cases hzj : z j <;> cases hz0 : z ⟨0, hN0⟩ <;> simp_all
    · have h1 : i ∉ A := Finset.disjoint_left.1 hdis hi
      have h2 : j ∉ A := Finset.disjoint_left.1 hdis hj
      rw [hmem] at h1 h2
      push_neg at h1 h2
      rw [h1, h2]

lemma cutRep_of_nonconst (hN0 : 0 < N) (z : Str N) (hz0 : z ≠ zeroStr N) (hz1 : z ≠ oneStr N) :
    ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) ∈ cutReps N := by
  unfold cutReps
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hall : ∀ i, z i = z ⟨0, hN0⟩ := fun i => by simpa using hne (mem_univ i)
    cases hc : z ⟨0, hN0⟩
    · apply hz0; funext i; rw [hall i, hc]; rfl
    · apply hz1; funext i; rw [hall i, hc]; rfl
  · intro i hi
    have : i = ⟨0, hN0⟩ := Fin.ext hi
    subst this
    simp


lemma pack_sum (hN0 : 0 < N) (β : QPartition N → ℝ) (a : ℝ) (z : Str N) :
    ∑ π : {π : QPartition N // IsKPartition k π}, (if BlockConst π.1 z then a * β π.1 else 0) =
      a * ∑ π ∈ (univ : Finset (QPartition N)).filter
        (fun π => IsKPartition k π ∧
          CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))), β π := by
  have h1 : ∀ π : {π : QPartition N // IsKPartition k π},
      (if BlockConst π.1 z then a * β π.1 else 0) =
        a * (if CutIn π.1 ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))
          then β π.1 else 0) := by
    intro π
    by_cases h : BlockConst π.1 z
    · rw [if_pos h, if_pos ((bc_iff_cutIn hN0 π.1 z).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((bc_iff_cutIn hN0 π.1 z).2 h'))]; simp
  simp_rw [h1]
  rw [← mul_sum]
  congr 1
  rw [sumK (fun π => if CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))
    then β π else 0)]
  rw [← Finset.sum_filter, Finset.filter_filter]

theorem lemma4_main (hN : 2 ≤ N) {β : QPartition N → ℝ} (hβ : IsPacking N k β)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h : 2 ^ (N - 1) * x / (1 - x) ≤ packVal N k β) (hk1 : 1 ≤ k) :
    IsKProducible k (rhoWN N x) := by
  have hN0 : 0 < N := by omega
  set V := packVal N k β with hV
  have hVsum : ∑ π : {π : QPartition N // IsKPartition k π}, β π.1 = V := by
    rw [sumK]; rfl
  have hV0 : 0 ≤ V := by rw [← hVsum]; exact sum_nonneg fun π _ => hβ.1 _
  have h1x : 0 < 1 - x := by linarith
  have hpow : (0 : ℝ) < 2 ^ N := by positivity
  have hxV : x = 0 ∨ 0 < V := by
    rcases hx0.eq_or_lt with h0 | h0
    · left; exact h0.symm
    · right
      have : 0 < 2 ^ (N - 1) * x / (1 - x) := by positivity
      linarith
  set al : QPartition N → ℝ := fun π => x / (2 * V) * β π with hal
  have hal0 : ∀ π, 0 ≤ al π := fun π => by
    have := hβ.1 π
    exact mul_nonneg (div_nonneg hx0 (by linarith)) this
  have hsumal : ∑ π : {π : QPartition N // IsKPartition k π}, al π.1 = x / 2 := by
    simp only [hal]; rw [← mul_sum, hVsum]
    rcases hxV with h0 | h0
    · simp [h0]
    · field_simp
  have hcoef : x / (2 * V) ≤ (1 - x) / 2 ^ N := by
    rcases hxV with h0 | h0
    · simp [h0]
    · rw [div_le_div_iff₀ (by positivity) hpow]
      have h' : 2 ^ (N - 1) * x ≤ V * (1 - x) := (div_le_iff₀ h1x).mp h
      have : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith
  set cd : Str N → ℝ := fun z =>
    if z = zeroStr N ∨ z = oneStr N then (1 - x) / 2 ^ N else
      (1 - x) / 2 ^ N - ∑ π : {π : QPartition N // IsKPartition k π},
        (if BlockConst π.1 z then al π.1 else 0) with hcd
  have hcd0 : ∀ z, 0 ≤ cd z := by
    intro z
    simp only [hcd]
    split_ifs with hz
    · positivity
    · push_neg at hz
      have hpk := pack_sum (k := k) hN0 β (x / (2 * V)) z
      have hpack := hβ.2 _ (cutRep_of_nonconst hN0 z hz.1 hz.2)
      have hnn : 0 ≤ x / (2 * V) := div_nonneg hx0 (by linarith)
      have : ∑ π : {π : QPartition N // IsKPartition k π},
          (if BlockConst π.1 z then al π.1 else 0) ≤ x / (2 * V) := by
        calc _ = ∑ π : {π : QPartition N // IsKPartition k π},
              (if BlockConst π.1 z then x / (2 * V) * β π.1 else 0) := rfl
          _ = _ := hpk
          _ ≤ x / (2 * V) * 1 := mul_le_mul_of_nonneg_left (by convert hpack) hnn
          _ = _ := mul_one _
      linarith
  -- the mixture
  let ι := ({π : QPartition N // IsKPartition k π} × (Finset (Fin N) → ZMod 4)) ⊕ Str N
  let w : ι → ℝ := Sum.elim (fun p => wK p.1.1 (al p.1.1) p.2) cd
  let ψ : ι → Vec N := Sum.elim (fun p => psiS p.1.1 p.2) deltaS
  let πf : ι → QPartition N := Sum.elim (fun p => p.1.1) (fun _ => ⊥)
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    rcases i with p | z
    · show 0 ≤ wK p.1.1 (al p.1.1) p.2
      unfold wK
      split_ifs
      · exact div_nonneg (mul_nonneg (hal0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · exact le_refl _
    · exact hcd0 z
  -- real identity
  have hreal : ∀ u v : Str N,
      ∑ π : {π : QPartition N // IsKPartition k π},
        (if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0) +
        (if u = v then cd u else 0) =
      (if (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N) then x / 2 else 0) +
        (if u = v then (1 - x) / 2 ^ N else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hD : Dcond u u := Or.inl rfl
      simp only [hD, and_true, if_true, and_self]
      by_cases h01 : u = zeroStr N ∨ u = oneStr N
      · have hbc : ∀ π : QPartition N, BlockConst π u := by
          intro π; rcases h01 with h | h <;> subst h
          · exact bc_zero π
          · exact bc_one π
        simp only [hbc, if_true, hsumal, hcd, h01, and_self]
      · simp only [hcd, h01, and_self, if_false, if_true]; ring
    · simp only [huv, if_false, add_zero]
      by_cases h01 : (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N)
      · have hD : Dcond u v := by
          rcases h01 with ⟨h1 | h1, h2 | h2⟩
          · exact absurd (h1.trans h2.symm) huv
          · right; right; exact ⟨h1, h2⟩
          · right; left; exact ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) huv
        have hbc : ∀ π : QPartition N, BlockConst π u ∧ BlockConst π v := by
          intro π
          rcases h01 with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;>
            exact ⟨by first | exact bc_zero π | exact bc_one π,
              by first | exact bc_zero π | exact bc_one π⟩
        simp only [hbc, hD, and_self, if_true, hsumal, h01]
      · have : ∀ π : {π : QPartition N // IsKPartition k π},
            (if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0) = 0 := by
          intro π
          rw [if_neg]
          rintro ⟨_, _, hD⟩
          apply h01
          rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h huv
          · exact ⟨Or.inr h1, Or.inl h2⟩
          · exact ⟨Or.inl h1, Or.inr h2⟩
        simp only [this, sum_const_zero, if_neg h01]
  have hent : ∀ u v : Str N,
      ∑ i, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i v)) = rhoWN N x u v := by
    intro u v
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [w, ψ, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ π : {π : QPartition N // IsKPartition k π},
        ∑ θ, ((wK π.1 (al π.1) θ : ℝ) : ℂ) * (psiS π.1 θ u * star (psiS π.1 θ v)) =
          ((if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0 : ℝ) : ℂ) :=
      fun π => pi_term hN0 π.1 (al π.1) u v
    simp only [h1]
    rw [diag_term cd u v, rho_entry, ← Complex.ofReal_sum, ← Complex.ofReal_add, hreal]
  have hψn : ∀ i, ∑ z, ‖ψ i z‖ ^ 2 = 1 := by
    intro i
    rcases i with p | z
    · exact psiS_norm p.1.1 p.2
    · exact deltaS_norm z
  have hψ1 : ∀ i, ∑ u, ψ i u * star (ψ i u) = 1 := by
    intro i
    have : ∀ u, ψ i u * star (ψ i u) = ((‖ψ i u‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [this]
    rw [← Complex.ofReal_sum, hψn i]; simp
  have hsum : ∑ i, w i = 1 := by
    have h1 : ((∑ i, w i : ℝ) : ℂ) = ∑ u, rhoWN N x u u := by
      rw [Complex.ofReal_sum]
      calc ∑ i, ((w i : ℝ) : ℂ) = ∑ i, ((w i : ℝ) : ℂ) * ∑ u, ψ i u * star (ψ i u) := by
            exact sum_congr rfl fun i _ => by rw [hψ1 i, mul_one]
        _ = ∑ i, ∑ u, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i u)) := by simp_rw [mul_sum]
        _ = ∑ u, ∑ i, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i u)) := sum_comm
        _ = _ := sum_congr rfl fun u _ => hent u u
    have h2 : ∑ u : Str N, ((if (u = zeroStr N ∨ u = oneStr N) ∧ (u = zeroStr N ∨ u = oneStr N)
        then x / 2 else 0) + (if u = u then (1 - x) / 2 ^ N else 0)) = 1 := by
      simp only [and_self, if_true, sum_add_distrib]
      have hne := zero_ne_one hN0
      have : ∀ u : Str N, (if u = zeroStr N ∨ u = oneStr N then x / 2 else 0) =
          (if u = zeroStr N then x / 2 else 0) + (if u = oneStr N then x / 2 else 0) := by
        intro u
        by_cases h0 : u = zeroStr N
        · subst h0; simp [hne]
        · by_cases h1 : u = oneStr N
          · subst h1; simp [hne.symm]
          · simp [h0, h1]
      simp_rw [this]
      rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ]
      simp [Fintype.card_fun]
      field_simp
      ring
    have h3 : ((∑ i, w i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [h1, ← h2, Complex.ofReal_sum]
      exact sum_congr rfl fun u _ => rho_entry N x u u
    exact_mod_cast h3
  refine isKProducible_of_fintype (ι := ι) w ψ πf hw0 hsum hψn ?_ ?_ ?_
  · intro i
    rcases i with p | z
    · exact p.1.2.2
    · intro B hB
      obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 hB
      simpa using hk1
  · intro i
    rcases i with p | z
    · exact psiS_prod hN0 p.1.1 p.2
    · exact deltaS_prod _ z
  · ext u v
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, pureOp]
    exact (hent u v).symm

end final
end Lyu2026GHZDepth

open Lyu2026GHZDepth

theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N)
    {β : QPartition N → ℝ} (hβ : IsPacking N k β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h : 2 ^ (N - 1) * x / (1 - x) ≤ packVal N k β) : IsKProducible k (rhoWN N x) :=
  lemma4_main hN hβ hx0 hx1 h hk1
