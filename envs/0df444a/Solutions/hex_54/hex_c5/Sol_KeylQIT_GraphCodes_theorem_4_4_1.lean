-- Prove2me | solution 1 for KeylQIT.GraphCodes.theorem_4_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:15:42.182369+00:00
-- url     : https://prove2.me/submissions/9854f314-2471-409b-bff1-e30c1a2ac1ab

import Mathlib
import Definitions.hex_14.hex_a6.Def_KeylQIT_GraphCodes_Detects
import Definitions.hex_68.hex_8c.Def_KeylQIT_GraphCodes_graphCode

open KeylQIT.GraphCodes Matrix

noncomputable def eph (d : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (d : ℂ))

lemma eph_add (d : ℕ) (m n : ℤ) : eph d (m + n) = eph d m * eph d n := by
  unfold eph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eph_zmod (d : ℕ) (hd : 0 < d) (n : ℤ) (h : (n : ZMod d) = 0) : eph d n = 1 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨k, rfl⟩ := h
  unfold eph
  rw [Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast; field_simp

lemma eph_orth (d : ℕ) (hd : 0 < d) (s : ℤ) :
    ∑ c : Fin d, eph d ((c : ℕ) * s) = if (s : ZMod d) = 0 then (d : ℂ) else 0 := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set ζ : ℂ := eph d s with hζ
  have h1 : ∀ c : ℕ, eph d ((c:ℤ) * s) = ζ ^ c := by
    intro c
    rw [hζ]; unfold eph
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : ∑ c : Fin d, eph d ((c : ℕ) * s) = ∑ c ∈ Finset.range d, ζ ^ c := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => ζ ^ c) d]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← h1]
  rw [h2]
  split_ifs with h
  · rw [eph_zmod d hd s h] at hζ
    rw [hζ]; simp
  · have hne : ζ ≠ 1 := by
      intro h'
      apply h
      rw [hζ] at h'
      unfold eph at h'
      rw [Complex.exp_eq_one_iff] at h'
      obtain ⟨k, hk⟩ := h'
      have hk2 : (s : ℂ) = k * d := by
        field_simp at hk
        linear_combination hk
      have hk3 : s = k * d := by exact_mod_cast hk2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨k, by rw [hk3]; ring⟩
    have hpow : ζ ^ d = 1 := by
      rw [hζ]; unfold eph
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨s, by push_cast; field_simp⟩
    rw [geom_sum_eq hne, hpow]; simp

section algebra
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

def Gz (k l : Fin N ⊕ Fin M) : ℤ := if G.Adj k l then 1 else 0

lemma Gz_symm (k l : Fin N ⊕ Fin M) : Gz G k l = Gz G l k := by
  unfold Gz; simp only [G.adj_comm k l]

def Jz (f : Fin N ⊕ Fin M → ℤ) : ℤ := ∑ k, ∑ l, f k * Gz G k l * f l

def sv (g : Fin N ⊕ Fin M → ℤ) (k : Fin N ⊕ Fin M) : ℤ := ∑ l, Gz G k l * g l

lemma Jz_diff (j j' : Fin N ⊕ Fin M → ℤ) :
    Jz G j - Jz G j' = 2 * ∑ k, j' k * sv G (j - j') k + ∑ k, (j - j') k * sv G (j - j') k := by
  set g := j - j' with hg
  have hj : j = j' + g := by rw [hg]; ring
  have h1 : ∑ k, ∑ l, g k * Gz G k l * j' l = ∑ k, j' k * sv G g k := by
    unfold sv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Gz_symm G k l]; ring
  have h2 : Jz G j = Jz G j' + ∑ k, j' k * sv G g k + ∑ k, ∑ l, g k * Gz G k l * j' l
      + ∑ k, g k * sv G g k := by
    rw [hj]; unfold Jz sv
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  rw [h2, h1]; ring

end algebra

section entry
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

def jv (x : Fin N → Fin d) (y : Fin M → Fin d) : Fin N ⊕ Fin M → ℤ :=
  fun k => (((Sum.elim x y k : Fin d) : ℕ) : ℤ)

noncomputable def kap (d M : ℕ) : ℝ := ((Real.sqrt d)⁻¹ ^ M : ℝ)

lemma gc_entry (x : Fin N → Fin d) (y : Fin M → Fin d) :
    graphCode d N M G y x = (kap d M : ℂ) *
      Complex.exp (Complex.I * (Real.pi : ℂ) / (d : ℂ) * ((Jz G (jv x y) : ℤ) : ℂ)) := by
  unfold graphCode kap
  congr 2
  unfold Jz jv Gz
  push_cast
  congr 1

lemma ent_eq (x x' : Fin N → Fin d) (y y' : Fin M → Fin d) :
    star (graphCode d N M G y' x') * graphCode d N M G y x =
      ((kap d M : ℂ)) ^ 2 * eph d (∑ k, jv x' y' k * sv G (jv x y - jv x' y') k) *
        Complex.exp (Complex.I * (Real.pi : ℂ) / (d : ℂ) *
          ((∑ k, (jv x y - jv x' y') k * sv G (jv x y - jv x' y') k : ℤ) : ℂ)) := by
  rw [gc_entry, gc_entry]
  have hk : star (kap d M : ℂ) = kap d M := by simp
  rw [star_mul', hk, Complex.star_def, ← Complex.exp_conj]
  have h := Jz_diff G (jv x y) (jv x' y')
  have e1 : ((Jz G (jv x y) : ℤ) : ℂ) = ((Jz G (jv x' y') : ℤ) : ℂ) +
      (2 * ((∑ k, jv x' y' k * sv G (jv x y - jv x' y') k : ℤ) : ℂ) +
        ((∑ k, (jv x y - jv x' y') k * sv G (jv x y - jv x' y') k : ℤ) : ℂ)) := by
    have : Jz G (jv x y) = Jz G (jv x' y') + (2 * ∑ k, jv x' y' k * sv G (jv x y - jv x' y') k +
        ∑ k, (jv x y - jv x' y') k * sv G (jv x y - jv x' y') k) := by linarith
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  calc _ = (kap d M : ℂ) ^ 2 * (Complex.exp ((starRingEnd ℂ) (Complex.I * ↑Real.pi / ↑d * ↑(Jz G (jv x' y'))))
          * Complex.exp (Complex.I * ↑Real.pi / ↑d * ↑(Jz G (jv x y)))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, e1]
      unfold eph
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, map_intCast]
      push_cast
      ring

end entry

lemma eph_sum {ι : Type*} [Fintype ι] (d : ℕ) (f : ι → ℤ) :
    eph d (∑ i, f i) = ∏ i, eph d (f i) := by
  unfold eph
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]

lemma sum_S {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (hd : 0 < d) (C : ℤ) (s : ι → ℤ) :
    ∑ q : ι → Fin d, eph d (C + ∑ i, ((q i : ℕ) : ℤ) * s i) =
      eph d C * (if ∀ i, (s i : ZMod d) = 0 then (d : ℂ) ^ (Fintype.card ι) else 0) := by
  have h1 : ∀ q : ι → Fin d, eph d (C + ∑ i, ((q i : ℕ) : ℤ) * s i)
      = eph d C * ∏ i, eph d (((q i : ℕ) : ℤ) * s i) := by
    intro q; rw [eph_add, eph_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin d)))
    (fun i c => eph d (((c : ℕ) : ℤ) * s i))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [eph_orth d hd]
  rw [Finset.prod_ite_zero]
  simp

lemma sum_split {d M : ℕ} (Z : Finset (Fin M)) (h : (Fin M → Fin d) → ℂ) :
    ∑ y, h y = ∑ p : ({m // m ∈ Z} → Fin d), ∑ q : ({m // m ∉ Z} → Fin d),
      h (fun m => if hm : m ∈ Z then p ⟨m, hm⟩ else q ⟨m, hm⟩) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun m => m ∈ Z) (fun _ => Fin d)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

section csum
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

def mrg (Z : Finset (Fin M)) (p : {m // m ∈ Z} → Fin d) (q : {m // m ∉ Z} → Fin d) : Fin M → Fin d :=
  fun m => if hm : m ∈ Z then p ⟨m, hm⟩ else q ⟨m, hm⟩

def uu (Z : Finset (Fin M)) (p : {m // m ∈ Z} → Fin d) : Fin M → ℤ :=
  fun m => if hm : m ∈ Z then (((p ⟨m, hm⟩ : Fin d) : ℕ) : ℤ) else 0

def g0 (Z : Finset (Fin M)) (p' p : {m // m ∈ Z} → Fin d) : Fin N ⊕ Fin M → ℤ :=
  Sum.elim (fun _ => 0) (fun m => uu Z p m - uu Z p' m)

def gx (x x' : Fin N → Fin d) : Fin N ⊕ Fin M → ℤ :=
  Sum.elim (fun n => (((x n : Fin d) : ℕ) : ℤ) - (((x' n : Fin d) : ℕ) : ℤ)) (fun _ => 0)

lemma g_dec (Z : Finset (Fin M)) (p' p : {m // m ∈ Z} → Fin d) (q : {m // m ∉ Z} → Fin d)
    (x x' : Fin N → Fin d) :
    jv x (mrg Z p q) - jv x' (mrg Z p' q) = g0 Z p' p + gx x x' := by
  funext k
  rcases k with n | m
  · simp [jv, g0, gx]
  · by_cases hm : m ∈ Z
    · simp [jv, g0, gx, mrg, uu, hm]
    · simp [jv, g0, gx, mrg, uu, hm]

lemma jsum (Z : Finset (Fin M)) (p' : {m // m ∈ Z} → Fin d) (q : {m // m ∉ Z} → Fin d)
    (x' : Fin N → Fin d) (sf : Fin N ⊕ Fin M → ℤ) :
    ∑ k, jv x' (mrg Z p' q) k * sf k =
      (∑ n, (((x' n : Fin d) : ℕ) : ℤ) * sf (Sum.inl n) + ∑ m ∈ Z, uu Z p' m * sf (Sum.inr m)) +
        ∑ k : {m // m ∉ Z}, (((q k : Fin d) : ℕ) : ℤ) * sf (Sum.inr k.1) := by
  have h1 : ∑ n : Fin N, jv x' (mrg Z p' q) (Sum.inl n) * sf (Sum.inl n) =
      ∑ n, (((x' n : Fin d) : ℕ) : ℤ) * sf (Sum.inl n) := by simp [jv]
  have h2 : ∑ m : Fin M, jv x' (mrg Z p' q) (Sum.inr m) * sf (Sum.inr m) =
      ∑ m ∈ Z, uu Z p' m * sf (Sum.inr m) +
        ∑ k : {m // m ∉ Z}, (((q k : Fin d) : ℕ) : ℤ) * sf (Sum.inr k.1) := by
    rw [← Finset.sum_add_sum_compl Z]
    congr 1
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      simp [jv, mrg, uu, hm]
    · rw [Finset.sum_subtype (Zᶜ) (p := fun m => m ∉ Z) (by simp)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [jv, mrg, k.2]
  rw [Fintype.sum_sum_type, h1, h2, add_assoc]

end csum

section keyh
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

lemma Gz_cast (a b : Fin N ⊕ Fin M) : ((Gz G a b : ℤ) : ZMod d) = G.adjMatrix (ZMod d) a b := by
  unfold Gz; simp [SimpleGraph.adjMatrix_apply]

lemma key_h (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0)
    (g : Fin N ⊕ Fin M → ℤ) (hz : ∀ m, m ∉ Z → g (Sum.inr m) = 0)
    (hA : ∀ m, m ∉ Z → ((sv G g (Sum.inr m) : ℤ) : ZMod d) = 0) :
    (∀ n, ((g (Sum.inl n) : ℤ) : ZMod d) = 0) ∧ ∀ k : Fin N, ((sv G g (Sum.inl k) : ℤ) : ZMod d) = 0 := by
  have hs : ∀ a, ((sv G g a : ℤ) : ZMod d) =
      ∑ n : Fin N, G.adjMatrix (ZMod d) a (Sum.inl n) * ((g (Sum.inl n) : ℤ) : ZMod d) +
        ∑ m ∈ Z, G.adjMatrix (ZMod d) a (Sum.inr m) * ((g (Sum.inr m) : ℤ) : ZMod d) := by
    intro a
    unfold sv
    push_cast
    rw [Fintype.sum_sum_type]
    simp only [Gz_cast]
    congr 1
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    rw [hz m hm]; simp
  obtain ⟨h1, h2⟩ := h (fun l => ((g l : ℤ) : ZMod d)) (fun k hk => by rw [← hs]; exact hA k hk)
  refine ⟨h1, fun k => ?_⟩
  rw [hs]
  simp only [h1, mul_zero, Finset.sum_const_zero, zero_add]
  exact h2 k

end keyh

section csum2
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

noncomputable def phi (d : ℕ) (Z : Finset (Fin M)) (p' p : {m // m ∈ Z} → Fin d) : ℂ :=
  if ∀ m, m ∉ Z → ((sv G (g0 Z p' p) (Sum.inr m) : ℤ) : ZMod d) = 0 then
    (kap d M : ℂ) ^ 2 * (d : ℂ) ^ (Fintype.card {m // m ∉ Z}) *
      eph d (∑ m ∈ Z, uu Z p' m * sv G (g0 Z p' p) (Sum.inr m)) *
      Complex.exp (Complex.I * (Real.pi : ℂ) / (d : ℂ) *
        ((∑ k, g0 Z p' p k * sv G (g0 Z p' p) k : ℤ) : ℂ))
  else 0

lemma c_sum (hd : 0 < d) (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0)
    (p' p : {m // m ∈ Z} → Fin d) (x' x : Fin N → Fin d) :
    ∑ q : {m // m ∉ Z} → Fin d,
        star (graphCode d N M G (mrg Z p' q) x') * graphCode d N M G (mrg Z p q) x =
      if x' = x then phi G d Z p' p else 0 := by
  classical
  obtain ⟨gg, hgg⟩ : ∃ gg, g0 Z p' p + gx x x' = gg := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, sv G gg = s := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, ∑ n, (((x' n : Fin d) : ℕ) : ℤ) * s (Sum.inl n) +
      ∑ m ∈ Z, uu Z p' m * s (Sum.inr m) = C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, Complex.exp (Complex.I * (Real.pi : ℂ) / (d : ℂ) *
      ((∑ k, gg k * s k : ℤ) : ℂ)) = E := ⟨_, rfl⟩
  have hq : ∀ q : {m // m ∉ Z} → Fin d,
      star (graphCode d N M G (mrg Z p' q) x') * graphCode d N M G (mrg Z p q) x =
      (kap d M : ℂ) ^ 2 * E * eph d (C + ∑ k : {m // m ∉ Z}, (((q k : Fin d) : ℕ) : ℤ) * s (Sum.inr k.1)) := by
    intro q
    rw [ent_eq, g_dec, hgg, jsum, hs, hC, hE]
    ring
  simp_rw [hq]
  rw [← Finset.mul_sum, sum_S d hd C (fun k : {m // m ∉ Z} => s (Sum.inr k.1))]
  have hz : ∀ m, m ∉ Z → gg (Sum.inr m) = 0 := by
    intro m hm; rw [← hgg]; simp [g0, gx, uu, hm]
  by_cases hxx : x' = x
  · subst hxx
    have hgg0 : gg = g0 Z p' p := by
      rw [← hgg]; funext k; rcases k with n | m <;> simp [g0, gx]
    have hs0 : s = sv G (g0 Z p' p) := by rw [← hs, hgg0]
    rw [if_pos rfl]
    by_cases hA : ∀ m, m ∉ Z → ((sv G (g0 Z p' p) (Sum.inr m) : ℤ) : ZMod d) = 0
    · have hA' : ∀ k : {m // m ∉ Z}, ((s (Sum.inr k.1) : ℤ) : ZMod d) = 0 := by
        intro k; rw [hs0]; exact hA k.1 k.2
      rw [if_pos hA']
      unfold phi
      rw [if_pos hA]
      obtain ⟨_, h2⟩ := key_h G Z h gg hz (by intro m hm; rw [hgg0]; exact hA m hm)
      have h3 : eph d (∑ n, (((x' n : Fin d) : ℕ) : ℤ) * s (Sum.inl n)) = 1 := by
        apply eph_zmod d hd
        push_cast
        apply Finset.sum_eq_zero
        intro n _
        have := h2 n
        rw [hs] at this
        rw [this, mul_zero]
      rw [← hC, eph_add, h3, ← hE, hgg0, hs0]
      ring
    · have hA' : ¬ ∀ k : {m // m ∉ Z}, ((s (Sum.inr k.1) : ℤ) : ZMod d) = 0 := by
        intro hh; apply hA; intro m hm; have := hh ⟨m, hm⟩; rw [hs0] at this; exact this
      rw [if_neg hA']
      unfold phi; rw [if_neg hA]; simp
  · rw [if_neg hxx]
    have hA' : ¬ ∀ k : {m // m ∉ Z}, ((s (Sum.inr k.1) : ℤ) : ZMod d) = 0 := by
      intro hh
      obtain ⟨h1, _⟩ := key_h G Z h gg hz (fun m hm => by rw [hs]; exact hh ⟨m, hm⟩)
      apply hxx
      funext n
      have := h1 n
      rw [← hgg] at this
      simp [g0, gx] at this
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at this
      rw [Nat.mod_eq_of_lt (x n).isLt, Nat.mod_eq_of_lt (x' n).isLt] at this
      exact Fin.ext this.symm
    rw [if_neg hA']; simp

end csum2

section final
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

lemma Tval (Z : Finset (Fin M)) (A : Fin M → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ m, m ∉ Z → A m = 1)
    (p' p : {m // m ∈ Z} → Fin d) (q' q : {m // m ∉ Z} → Fin d) :
    tensorOp A (mrg Z p' q') (mrg Z p q) =
      (if q' = q then 1 else 0) * ∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k) := by
  unfold tensorOp
  rw [← Finset.prod_mul_prod_compl Z, mul_comm]
  congr 1
  · rw [Finset.prod_subtype (Zᶜ) (p := fun m => m ∉ Z) (by simp)]
    have : ∀ k : {m // m ∉ Z}, A k.1 (mrg Z p' q' k.1) (mrg Z p q k.1) =
        if q' k = q k then 1 else 0 := by
      intro k
      rw [hA k.1 k.2]
      simp [mrg, k.2, Matrix.one_apply]
    rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    congr 1
    apply propext
    exact ⟨fun h => funext h, fun h k => by rw [h]⟩
    all_goals infer_instance
  · rw [← Finset.prod_coe_sort Z]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp [mrg, k.2]

end final

section final2
variable {d N M : ℕ} (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj]

lemma gen (hd : 0 < d) (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0)
    (A : Fin M → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ m, m ∉ Z → A m = 1) :
    ∃ Ω : ℂ, (graphCode d N M G)ᴴ * tensorOp A * graphCode d N M G = Ω • 1 := by
  classical
  refine ⟨∑ p', ∑ p, (∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k)) * phi G d Z p' p, ?_⟩
  ext x' x
  have e1 : ((graphCode d N M G)ᴴ * tensorOp A * graphCode d N M G) x' x =
      ∑ p', ∑ p, (∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k)) *
        (if x' = x then phi G d Z p' p else 0) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [sum_split Z]
    refine Finset.sum_congr rfl (fun p' _ => ?_)
    have h1 : ∀ q' : {m // m ∉ Z} → Fin d, ∑ y : Fin M → Fin d,
        star (graphCode d N M G (mrg Z p' q') x') * tensorOp A (mrg Z p' q') y *
          graphCode d N M G y x =
        ∑ p : {m // m ∈ Z} → Fin d, ∑ q : {m // m ∉ Z} → Fin d,
          star (graphCode d N M G (mrg Z p' q') x') *
            ((if q' = q then 1 else 0) * ∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k)) *
            graphCode d N M G (mrg Z p q) x := by
      intro q'
      rw [sum_split Z]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      show star (graphCode d N M G (mrg Z p' q') x') * tensorOp A (mrg Z p' q') (mrg Z p q) *
        graphCode d N M G (mrg Z p q) x = _
      rw [Tval Z A hA]
    show ∑ q' : {m // m ∉ Z} → Fin d, ∑ y : Fin M → Fin d,
        star (graphCode d N M G (mrg Z p' q') x') * tensorOp A (mrg Z p' q') y *
          graphCode d N M G y x = _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_comm]
    have h2 : ∀ q : {m // m ∉ Z} → Fin d, ∑ q' : {m // m ∉ Z} → Fin d,
        star (graphCode d N M G (mrg Z p' q') x') *
            ((if q' = q then 1 else 0) * ∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k)) *
            graphCode d N M G (mrg Z p q) x =
        (∏ k : {m // m ∈ Z}, A k.1 (p' k) (p k)) *
          (star (graphCode d N M G (mrg Z p' q) x') * graphCode d N M G (mrg Z p q) x) := by
      intro q
      rw [Finset.sum_eq_single q (fun q' _ hq' => by simp [hq']) (by simp)]
      simp; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, c_sum G hd Z h p' p x' x]
  rw [e1]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxx : x' = x
  · subst hxx; simp
  · simp [hxx]

end final2

theorem solution (d N M : ℕ) (hd : 0 < d) (G : SimpleGraph (Fin N ⊕ Fin M))
    [DecidableRel G.Adj] (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0) :
    Detects (graphCode d N M G) Z := by
  classical
  set V := graphCode d N M G with hV
  have key : ∀ F ∈ errorSpace d M Z, ∃ Ω : ℂ, Vᴴ * F * V = Ω • 1 := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro T ⟨A, hA, rfl⟩
      exact gen G hd Z h A hA
    · exact ⟨0, by simp⟩
    · rintro F₁ F₂ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
    · rintro c F _ ⟨a, ha⟩
      exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩
  intro F hF
  obtain ⟨Ω, hΩ⟩ := key F hF
  refine ⟨Ω, fun ψ φ => ?_⟩
  have e : star (V *ᵥ ψ) ⬝ᵥ (F *ᵥ (V *ᵥ φ)) = star ψ ⬝ᵥ ((Vᴴ * F * V) *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
  rw [e, hΩ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
