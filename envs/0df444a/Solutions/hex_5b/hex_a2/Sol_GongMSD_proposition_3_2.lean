-- Prove2me | solution 1 for GongMSD.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T08:22:31.843425+00:00
-- url     : https://prove2.me/submissions/1711ae2e-f0b5-4fc9-a449-72fe74d162f8

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

-- e63_sub_sum, e63_coset: reused from our accepted proof of GongMSD.norm_gate_criterion_eq63.
theorem e63_sub_sum {m : ℕ} (k : ℕ) {M : Type*} [AddCommMonoid M] (f : {a : Fin m // k ≤ a.val} → M) :
    ∑ i, f i = ∑ a : Fin m, if h : k ≤ a.val then f ⟨a, h⟩ else 0 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩) (by simp) (by
    intro a _ b _ h
    have := congrArg Subtype.val h
    exact Subtype.ext this)
    (by intro b _; exact ⟨⟨b.1, (Finset.mem_filter.mp b.2).2⟩, by simp, rfl⟩) (by intro a _; rfl))

theorem e63_coset (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (u : Fin m → BinField s) (x : ι → BinField s)
    (hx : x - logicalWord G k u ∈ stabSpace G k) :
    ∃ z : Fin m → BinField s, x = ∑ a, z a • G a ∧ ∀ a : Fin m, a.val < k → z a = u a := by
  have hset : {v | ∃ a : Fin m, k ≤ a.val ∧ G a = v} =
      Set.range (fun a : {a : Fin m // k ≤ a.val} => G a.1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
  rw [stabSpace, hset, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun a => if h : k ≤ a.val then c ⟨a, h⟩ else u a, ?_, ?_⟩
  · have hx' : x = logicalWord G k u + ∑ i, c i • G i.1 := by rw [hc]; abel
    rw [hx', logicalWord, e63_sub_sum k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : k ≤ a.val
    · rw [if_neg (by omega), dif_pos h, zero_add]; simp only [dif_pos h]
    · rw [if_pos (by omega), dif_neg h, add_zero]; simp only [dif_neg h]
  · intro a ha
    simp only [dif_neg (show ¬ k ≤ a.val by omega)]

/-- The bit `[x ≠ 0]` as a natural number. -/
noncomputable def e63tb (s : ℕ) (x : BinField s) : ℕ := if x = 0 then 0 else 1

theorem p32_tr_one (s : ℕ) : ∃ y : BinField s, tr y = 1 :=
  Algebra.trace_surjective (ZMod 2) (BinField s) 1

theorem p32_sgn0 : sgn 0 = 1 := by simp [sgn]

theorem p32_tr0 (s : ℕ) : tr (0 : BinField s) = 0 := by unfold tr; exact map_zero _

theorem p32_sgn1 : sgn 1 = -1 := by
  unfold sgn
  rw [ZMod.val_one]
  norm_num

theorem p32_lw0 {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) : logicalWord G k 0 = 0 := by
  unfold logicalWord
  exact Finset.sum_eq_zero fun a _ => by simp

theorem p32_Z_apply {s n : ℕ} (v : Fin n → BinField s) (ψ : QuditVec s (Fin n))
    (x : Fin n → BinField s) : (quditZ v *ᵥ ψ) x = sgn (tr (v ⬝ᵥ x)) * ψ x := by
  rw [quditZ, mulVec_diagonal]

/-- Code-space vectors are constant on cosets of `𝒢₀`. -/
theorem p32_const {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (ψ : QuditVec s (Fin n))
    (hψ : ψ ∈ codeSpace G k) (x g : Fin n → BinField s) (hg : g ∈ stabSpace G k) :
    ψ (x + g) = ψ x := by
  induction hψ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    unfold codeState
    have : x + g - logicalWord G k u = (x - logicalWord G k u) + g := by abel
    rw [this, Submodule.add_mem_iff_left _ hg]
  | zero => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
  | smul c a _ ha => simp only [Pi.smul_apply, ha]

theorem p32_cs_mem {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (u : Fin m → BinField s) :
    codeState G k u ∈ codeSpace G k := Submodule.subset_span ⟨u, rfl⟩

/-- On a code state, `Z(v)` with `v ⊥ 𝒢₀` is the phase `sgn(tr(v·w_u))`. -/
theorem p32_Z_cs {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (v : Fin n → BinField s)
    (hv : IsOrthTo v (stabSpace G k)) (u : Fin m → BinField s) :
    quditZ v *ᵥ codeState G k u = sgn (tr (v ⬝ᵥ logicalWord G k u)) • codeState G k u := by
  funext x
  rw [p32_Z_apply, Pi.smul_apply, smul_eq_mul]
  unfold codeState
  split_ifs with hx
  · have : v ⬝ᵥ x = v ⬝ᵥ logicalWord G k u := by
      have h0 := hv _ hx
      rw [dotProduct_sub, sub_eq_zero] at h0
      exact h0
    rw [this]
  · simp

theorem p32_orth_span {s n : ℕ} (v : Fin n → BinField s) (S : Set (Fin n → BinField s))
    (h : ∀ w ∈ S, v ⬝ᵥ w = 0) : IsOrthTo v (Submodule.span (BinField s) S) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- `Z(v)` preserves the code iff `v ⊥ 𝒢₀`. -/
theorem p32_pres {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (v : Fin n → BinField s) :
    (∀ ψ ∈ codeSpace G k, quditZ v *ᵥ ψ ∈ codeSpace G k) ↔ IsOrthTo v (stabSpace G k) := by
  constructor
  · intro hp
    by_contra hno
    unfold IsOrthTo at hno
    push Not at hno
    obtain ⟨g, hg, hc⟩ := hno
    obtain ⟨y, hy⟩ := p32_tr_one s
    set lam := y / (v ⬝ᵥ g)
    have hg' : lam • g ∈ stabSpace G k := Submodule.smul_mem _ _ hg
    have hdot : v ⬝ᵥ (lam • g) = y := by
      rw [dotProduct_smul, smul_eq_mul]; exact div_mul_cancel₀ y hc
    have hmem := hp _ (p32_cs_mem G k 0)
    have h1 := p32_const G k _ hmem 0 (lam • g) hg'
    rw [zero_add, p32_Z_apply, p32_Z_apply, hdot, hy, dotProduct_zero, p32_tr0] at h1
    unfold codeState at h1
    rw [p32_lw0, sub_zero, sub_zero, if_pos hg', if_pos (Submodule.zero_mem _), p32_sgn0,
      p32_sgn1] at h1
    norm_num at h1
  · intro hv ψ hψ
    induction hψ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      rw [p32_Z_cs G k v hv u]
      exact Submodule.smul_mem _ _ (p32_cs_mem G k u)
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ _ ha

theorem p32_lw_mem {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (u : Fin m → BinField s) :
    logicalWord G k u ∈ rowSpace G := by
  unfold logicalWord
  refine Submodule.sum_mem _ fun a _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · exact Submodule.zero_mem _

/-- For `v ⊥ 𝒢₀`, `Z(v)` is a scalar on the code iff `v ⊥ 𝒢`. -/
theorem p32_scalar {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (v : Fin n → BinField s)
    (hv : IsOrthTo v (stabSpace G k)) :
    (∃ c : ℂ, ∀ ψ ∈ codeSpace G k, quditZ v *ᵥ ψ = c • ψ) ↔ IsOrthTo v (rowSpace G) := by
  constructor
  · intro ⟨c, hc⟩
    by_contra hno
    have hrow : ∃ a : Fin m, v ⬝ᵥ G a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hno (p32_orth_span v _ (by rintro w ⟨a, rfl⟩; exact hall a))
    obtain ⟨a, ha⟩ := hrow
    have hak : a.val < k := by
      by_contra hk
      exact ha (hv _ (Submodule.subset_span ⟨a, by omega, rfl⟩))
    obtain ⟨y, hy⟩ := p32_tr_one s
    set lam := y / (v ⬝ᵥ G a)
    let u : Fin m → BinField s := fun b => if b = a then lam else 0
    have hlw : logicalWord G k u = lam • G a := by
      unfold logicalWord
      rw [Finset.sum_eq_single a]
      · simp [u, hak]
      · intro b _ hb; simp [u, hb]
      · simp
    have h0 := congrFun (hc _ (p32_cs_mem G k 0)) 0
    rw [p32_Z_apply, dotProduct_zero, p32_tr0, p32_sgn0, Pi.smul_apply, smul_eq_mul] at h0
    have hcs0 : codeState G k 0 0 = 1 := by
      unfold codeState; rw [p32_lw0, sub_zero, if_pos (Submodule.zero_mem _)]
    rw [hcs0, one_mul, mul_one] at h0
    have h1 := congrFun (hc _ (p32_cs_mem G k u)) (logicalWord G k u)
    rw [p32_Z_apply, Pi.smul_apply, smul_eq_mul, ← h0] at h1
    have hcs1 : codeState G k u (logicalWord G k u) = 1 := by
      unfold codeState; rw [sub_self, if_pos (Submodule.zero_mem _)]
    rw [hcs1, hlw, dotProduct_smul, smul_eq_mul,
      show lam * (v ⬝ᵥ G a) = y from div_mul_cancel₀ y ha, hy, p32_sgn1] at h1
    norm_num at h1
  · intro hr
    refine ⟨1, fun ψ hψ => ?_⟩
    rw [one_smul]
    induction hψ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      rw [p32_Z_cs G k v hv u, hr _ (p32_lw_mem G k u), p32_tr0, p32_sgn0, one_smul]
    | zero => rw [mulVec_zero]
    | add a b _ _ ha hb => rw [mulVec_add, ha, hb]
    | smul c a _ ha => rw [mulVec_smul, ha]

theorem p32_dist {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) :
    quantumZDistance G k = zDistance G k := by
  unfold quantumZDistance zDistance zDistanceOf
  refine iInf_congr fun v => ?_
  by_cases hv : IsOrthTo v (stabSpace G k)
  · rw [iInf_pos ((p32_pres G k v).2 hv), iInf_pos hv]
    exact iInf_congr_Prop (not_congr (p32_scalar G k v hv)) fun _ => rfl
  · rw [iInf_neg (fun h => hv ((p32_pres G k v).1 h)), iInf_neg hv]

/-- Extend a logical vector by zeros. -/
def p32ext {s : ℕ} (k m : ℕ) (w : Fin k → BinField s) : Fin m → BinField s :=
  fun a => if h : a.val < k then w ⟨a.val, h⟩ else 0

/-- Restrict to the logical coordinates. -/
def p32res {s : ℕ} {k m : ℕ} (hkm : k ≤ m) (u : Fin m → BinField s) : Fin k → BinField s :=
  fun i => u ⟨i.val, lt_of_lt_of_le i.2 hkm⟩

theorem p32_cs_res {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (hkm : k ≤ m)
    (u : Fin m → BinField s) : codeState G k u = codeState G k (p32ext k m (p32res hkm u)) := by
  have : logicalWord G k u = logicalWord G k (p32ext k m (p32res hkm u)) := by
    unfold logicalWord
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · simp [p32ext, p32res, ha]
    · rfl
  unfold codeState; rw [this]

/-- Distinct logical vectors give distinct cosets (the rows are independent). -/
theorem p32_inj {s n m : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ) (hkm : k ≤ m)
    (hG : LinearIndependent (BinField s) G) (w w' : Fin k → BinField s)
    (h : logicalWord G k (p32ext k m w) - logicalWord G k (p32ext k m w') ∈ stabSpace G k) :
    w = w' := by
  have hset : {v | ∃ a : Fin m, k ≤ a.val ∧ G a = v} =
      Set.range (fun a : {a : Fin m // k ≤ a.val} => G a.1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
  rw [stabSpace, hset, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, hc⟩ := h
  rw [e63_sub_sum k] at hc
  unfold logicalWord at hc
  rw [← Finset.sum_sub_distrib] at hc
  let dd : Fin m → BinField s := fun a =>
    (if h : k ≤ a.val then c ⟨a, h⟩ else 0) -
      (if a.val < k then p32ext k m w a - p32ext k m w' a else 0)
  have hz : ∑ a, dd a • G a = 0 := by
    rw [← sub_eq_zero.mpr hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < k
    · have hk : ¬ k ≤ a.val := by omega
      simp [dd, ha, hk, sub_smul]
    · have hk : k ≤ a.val := by omega
      simp [dd, ha, hk]
  have hcoef := Fintype.linearIndependent_iff.1 hG _ hz
  funext i
  have hm : i.val < m := lt_of_lt_of_le i.2 hkm
  have := hcoef ⟨i.val, hm⟩
  have hk : ¬ k ≤ i.val := by omega
  simp only [dd, hk, i.2, dif_neg, not_false_eq_true, if_true, zero_sub, neg_eq_zero,
    sub_eq_zero, p32ext, dif_pos] at this
  exact this

theorem p32_dim {s n m : ℕ} (hs : 1 ≤ s) (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) : Module.finrank ℂ (codeSpace G k) = (2 ^ s) ^ k := by
  obtain ⟨-, hkm, hli⟩ := hG
  let f : (Fin k → BinField s) → QuditVec s (Fin n) := fun w => codeState G k (p32ext k m w)
  have hrange : Set.range (codeState G k) = Set.range f := by
    ext ψ
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨p32res hkm u, (p32_cs_res G k hkm u).symm⟩
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
  have hval : ∀ w w', f w (logicalWord G k (p32ext k m w')) = if w = w' then 1 else 0 := by
    intro w w'
    simp only [f, codeState]
    by_cases hw : w = w'
    · subst hw; rw [sub_self, if_pos (Submodule.zero_mem _), if_pos rfl]
    · rw [if_neg hw, if_neg]
      intro hmem
      have := p32_inj G k hkm hli w' w hmem
      exact hw this.symm
  have hlin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w0
    have := congrFun hc (logicalWord G k (p32ext k m w0))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at this
    exact this
  unfold codeSpace
  rw [hrange, finrank_span_eq_card hlin, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 s (by omega)

theorem p32_main (s : ℕ) (hs : 1 ≤ s) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) :
    Module.finrank ℂ (codeSpace G k) = (2 ^ s) ^ k ∧ quantumZDistance G k = zDistance G k :=
  ⟨p32_dim hs G k hG, p32_dist G k⟩

end GongMSD

open GongMSD in
theorem solution (s : ℕ) (hs : 1 ≤ s) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) :
    Module.finrank ℂ (codeSpace G k) = (2 ^ s) ^ k ∧ quantumZDistance G k = zDistance G k :=
  p32_main s hs G k hG
