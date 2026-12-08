-- Prove2me | solution 1 for OptDQI.lemma_E_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:24:57.427675+00:00
-- url     : https://prove2.me/submissions/07e41dbb-de78-4008-b8e0-5f88836f3d9c

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

/-! OptDQI Lemma E.3. The sign-character lemmas `sgnZ`, `sgnZ_add`, `sgnZ_sum`, `sgn_ip`,
`sum_sgn_ip` are reused from our accepted proof of OptDQI.corollary_E_1 (Prove2Me, 2026-12-09),
Apache 2.0. -/

namespace OptDQI

/-- The sign character `z ↦ (-1)^z` of `ZMod 2`, valued in `ℤ`. -/
def sgnZ (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma sgnZ_add (a b : ZMod 2) : sgnZ (a + b) = sgnZ a * sgnZ b := by
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> decide

lemma sgnZ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgnZ (∑ i ∈ s, f i) = ∏ i ∈ s, sgnZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgnZ_add, ih]

lemma sgn_ip {k : ℕ} (x y : Fin k → ZMod 2) : sgnZ (ip x y) = ∏ i, sgnZ (x i * y i) :=
  sgnZ_sum _ _

lemma sum_sgn_ip (k : ℕ) : ∑ w : V k, sgnZ (ip w.1 w.2) = 2 ^ k := by
  rw [Fintype.sum_prod_type]
  simp only [sgn_ip]
  have h1 : ∀ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, ∏ i, sgnZ (x i * y i) =
      ∏ i, ∑ b : ZMod 2, sgnZ (x i * b) := fun x =>
    (Fintype.prod_sum (fun i b => sgnZ (x i * b))).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun i a => ∑ b : ZMod 2, sgnZ (a * b))]
  have h2 : ∑ a : ZMod 2, ∑ b : ZMod 2, sgnZ (a * b) = 2 := by decide
  simp [h2]

lemma e3_finrankV (k : ℕ) : Module.finrank (ZMod 2) (V k) = 2 * k := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]; ring

/-- A hyperplane of `F₂^{2k}` is a level set of a nonzero linear functional. -/
lemma e3_functional (k : ℕ) (A : AffineSubspace (ZMod 2) (V k)) (hA : (A : Set (V k)).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction + 1 = 2 * k) :
    ∃ f : V k →ₗ[ZMod 2] ZMod 2, f ≠ 0 ∧ ∃ e : ZMod 2, ∀ w, w ∈ A ↔ f w = e := by
  obtain ⟨p, hp⟩ := hA
  have hlt : A.direction < ⊤ := by
    rw [lt_top_iff_ne_top]; intro h
    rw [h, finrank_top, e3_finrankV] at hdim
    omega
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hrange : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
      calc _ ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self _
    have h2 : LinearMap.range f ≠ ⊥ := by rwa [Ne, LinearMap.range_eq_bot]
    have h3 : Module.finrank (ZMod 2) (LinearMap.range f) ≠ 0 :=
      fun h => h2 (Submodule.finrank_eq_zero.mp h)
    omega
  have hker : A.direction = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have := f.finrank_range_add_finrank_ker
    rw [e3_finrankV, hrange] at this; omega
  refine ⟨f, hf0, f p, fun w => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hker, LinearMap.mem_ker, vsub_eq_sub,
    map_sub, sub_eq_zero]

/-- Coordinates of a linear functional on `F₂^k × F₂^k`. -/
lemma e3_repr (k : ℕ) (f : V k →ₗ[ZMod 2] ZMod 2) (w : V k) :
    f w = ip w.1 (fun i => f ((fun j => if i = j then 1 else 0), 0)) +
      ip w.2 (fun i => f (0, (fun j => if i = j then 1 else 0))) := by
  obtain ⟨x, y⟩ := w
  have h : ((x, y) : V k) = LinearMap.inl (ZMod 2) _ _ x + LinearMap.inr (ZMod 2) _ _ y := by simp
  rw [h, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply (f := f),
    LinearMap.pi_apply_eq_sum_univ (f ∘ₗ LinearMap.inl _ _ _) x,
    LinearMap.pi_apply_eq_sum_univ (f ∘ₗ LinearMap.inr _ _ _) y]
  simp [ip]

lemma e3_ip_add {k : ℕ} (x u y v : Fin k → ZMod 2) :
    ip (x + u) (y + v) = ip x y + ip x v + ip u y + ip u v := by
  simp only [ip, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

lemma e3_ip_comm {k : ℕ} (x y : Fin k → ZMod 2) : ip x y = ip y x := by
  simp only [ip, mul_comm]

lemma e3_sgn_vals (z : ZMod 2) : sgnZ z = 1 ∨ sgnZ z = -1 := by
  unfold sgnZ; split_ifs <;> simp

/-- Translation invariance of sums over `V k`. -/
lemma e3_shift {k : ℕ} (g : V k → ℤ) (w0 : V k) : ∑ w, g (w + w0) = ∑ w, g w :=
  Equiv.sum_comp (Equiv.addRight w0) g

lemma e3_sum_f (k : ℕ) (f : V k →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) : ∑ w, sgnZ (f w) = 0 := by
  obtain ⟨w0, hw0⟩ : ∃ w0, f w0 ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have h1 : f w0 = 1 := by
    have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    exact (hz _).resolve_left hw0
  have h := e3_shift (fun w => sgnZ (f w)) w0
  simp only [map_add, sgnZ_add, h1] at h
  have hs1 : sgnZ 1 = -1 := rfl
  rw [hs1, ← Finset.sum_mul] at h
  linarith

lemma e3_sum_qf (k : ℕ) (f : V k →ₗ[ZMod 2] ZMod 2) :
    ∃ c : ZMod 2, ∑ w : V k, sgnZ (ip w.1 w.2 + f w) = sgnZ c * 2 ^ k := by
  set α : Fin k → ZMod 2 := fun i => f ((fun j => if i = j then 1 else 0), 0)
  set β : Fin k → ZMod 2 := fun i => f (0, (fun j => if i = j then 1 else 0))
  refine ⟨ip β α, ?_⟩
  have hpt : ∀ w : V k, sgnZ (ip w.1 w.2 + f w) =
      sgnZ (ip (w + (β, α)).1 (w + (β, α)).2) * sgnZ (ip β α) := by
    intro w
    rw [← sgnZ_add, e3_repr k f w]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    rw [e3_ip_add, e3_ip_comm β w.2]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    linear_combination -(h2 (ip β α))
  simp only [hpt]
  rw [← Finset.sum_mul, e3_shift (fun w => sgnZ (ip w.1 w.2)) (β, α), sum_sgn_ip]
  ring

lemma e3_ind (u e v : ZMod 2) :
    4 * (if u = e ∧ v = 0 then 1 else 0 : ℤ) = (1 + sgnZ (u + e)) * (1 + sgnZ v) ∧
    4 * (if u = e ∧ v = 1 then 1 else 0 : ℤ) = (1 + sgnZ (u + e)) * (1 - sgnZ v) := by
  revert u e v; decide

theorem e3_main (k : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction + 1 = 2 * k) :
    ((A : Set (V k)) ∩ Rset k).ncard ≤ 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      ((A : Set (V k)) ∩ Sset k).ncard ≤ 2 ^ (2 * k - 2) := by
  classical
  obtain ⟨f, hf0, e, hAe⟩ := e3_functional k A hA hdim
  have hset : ∀ c : ZMod 2, (A : Set (V k)) ∩ {w | ip w.1 w.2 = c} =
      ↑(Finset.univ.filter (fun w : V k => f w = e ∧ ip w.1 w.2 = c)) := by
    intro c; ext w; simp [hAe]
  have hcount : ∀ c : ZMod 2,
      (4 * ((A : Set (V k)) ∩ {w | ip w.1 w.2 = c}).ncard : ℤ) =
        ∑ w : V k, 4 * (if f w = e ∧ ip w.1 w.2 = c then 1 else 0 : ℤ) := by
    intro c
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, ← Finset.mul_sum]
    push_cast; rfl
  obtain ⟨c, hc⟩ := e3_sum_qf k f
  have hF := e3_sum_f k f hf0
  have hQ := sum_sgn_ip k
  have hcard : (Fintype.card (V k) : ℤ) = 2 ^ (2 * k) := by
    simp [Fintype.card_prod, ZMod.card, ← pow_add, two_mul]
  have hRpt : ∀ w : V k, 4 * (if f w = e ∧ ip w.1 w.2 = 0 then 1 else 0 : ℤ) =
      1 + sgnZ e * sgnZ (f w) + sgnZ (ip w.1 w.2) + sgnZ e * sgnZ (ip w.1 w.2 + f w) := by
    intro w; rw [(e3_ind _ _ _).1, sgnZ_add, sgnZ_add (ip _ _)]; ring
  have hSpt : ∀ w : V k, 4 * (if f w = e ∧ ip w.1 w.2 = 1 then 1 else 0 : ℤ) =
      1 + sgnZ e * sgnZ (f w) - sgnZ (ip w.1 w.2) - sgnZ e * sgnZ (ip w.1 w.2 + f w) := by
    intro w; rw [(e3_ind _ _ _).2, sgnZ_add, sgnZ_add (ip _ _)]; ring
  have hR := hcount 0
  have hS := hcount 1
  simp only [hRpt, Finset.sum_add_distrib, ← Finset.mul_sum, hF, hQ, hc, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hR
  simp only [hSpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hF, hQ, hc,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hS
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e1, Nat.add_sub_cancel]
  simp only [Rset, Sset]
  have hP : (0 : ℤ) < 2 ^ m := by positivity
  have h4 : (2 : ℤ) ^ (2 * (m + 1)) = 4 * (2 ^ m) ^ 2 := by ring
  have h2 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h2m : (2 : ℤ) ^ (2 * m) = (2 ^ m) ^ 2 := by ring
  rw [h4, h2] at hR hS
  constructor
  · zify; rw [h2m]
    rcases e3_sgn_vals e with he | he <;> rcases e3_sgn_vals c with hc' | hc' <;>
      simp only [he, hc'] at hR <;> nlinarith
  · zify; rw [h2m]
    rcases e3_sgn_vals e with he | he <;> rcases e3_sgn_vals c with hc' | hc' <;>
      simp only [he, hc'] at hS <;> nlinarith

end OptDQI

theorem solution (k : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (OptDQI.V k))
    (hA : (A : Set (OptDQI.V k)).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction + 1 = 2 * k) :
    ((A : Set (OptDQI.V k)) ∩ OptDQI.Rset k).ncard ≤ 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      ((A : Set (OptDQI.V k)) ∩ OptDQI.Sset k).ncard ≤ 2 ^ (2 * k - 2) :=
  OptDQI.e3_main k hk A hA hdim
