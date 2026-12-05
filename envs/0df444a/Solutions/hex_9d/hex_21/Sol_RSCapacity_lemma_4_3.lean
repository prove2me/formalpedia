-- Prove2me | solution 1 for RSCapacity.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:57.020668+00:00
-- url     : https://prove2.me/submissions/4834d1c4-d978-4ba2-81ef-aa160d379ff1

import Mathlib
import Definitions.hex_d3.hex_04.Def_RSCapacity_InterpSpace

set_option autoImplicit false

namespace RSCapacity

open scoped BigOperators
open MvPolynomial

private abbrev Params43 (r : ℕ) := ℕ × ℕ × ℕ × (Fin (r - 1) → ℕ)

private noncomputable def exp43 (r : ℕ) (p : Params43 r) : Fin (r + 2) →₀ ℕ :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2.1 + Finsupp.single 2 p.2.2.1 +
    ∑ i, Finsupp.single (tailIdx r i) (p.2.2.2 i)

private theorem monomial43 {F : Type*} [Field F] {r : ℕ} (a b c : ℕ)
    (v : Fin (r - 1) → ℕ) :
    interpMonomial (F := F) (r := r) a b c v = monomial (exp43 r (a, b, c, v)) 1 := by
  classical
  simp only [interpMonomial, exp43, X_pow_eq_monomial, ← monomial_sum_one, monomial_mul, one_mul]

private theorem exp43_injective (r : ℕ) (hr : 1 ≤ r) : Function.Injective (exp43 r) := by
  classical
  have v0 : (0 : Fin (r + 2)).val = 0 := rfl
  have v1 : (1 : Fin (r + 2)).val = 1 := by
    change 1 % (r + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have v2 : (2 : Fin (r + 2)).val = 2 := by
    change 2 % (r + 2) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have vt (i : Fin (r - 1)) : (tailIdx r i).val = i.val + 3 := rfl
  have neVal {i j : Fin (r + 2)} (h : i.val ≠ j.val) : i ≠ j :=
    fun e => h (congrArg Fin.val e)
  have h01 : (0 : Fin (r + 2)) ≠ 1 := neVal (by rw [v0, v1]; decide)
  have h02 : (0 : Fin (r + 2)) ≠ 2 := neVal (by rw [v0, v2]; decide)
  have h12 : (1 : Fin (r + 2)) ≠ 2 := neVal (by rw [v1, v2]; decide)
  have h0 (i : Fin (r - 1)) : tailIdx r i ≠ 0 := neVal (by rw [vt, v0]; omega)
  have h1 (i : Fin (r - 1)) : tailIdx r i ≠ 1 := neVal (by rw [vt, v1]; omega)
  have h2 (i : Fin (r - 1)) : tailIdx r i ≠ 2 := neVal (by rw [vt, v2]; omega)
  have ht : Function.Injective (tailIdx r) := by
    intro i j h
    have e := congrArg Fin.val h
    rw [vt, vt] at e
    apply Fin.ext
    omega
  let decode (d : Fin (r + 2) →₀ ℕ) : Params43 r := (d 0, d 1, d 2, fun i => d (tailIdx r i))
  suffices h : Function.LeftInverse decode (exp43 r) from h.injective
  rintro ⟨a, b, c, v⟩
  simp [decode, exp43, Finsupp.finsetSum_apply, Finsupp.single_apply, h01, h02, h12,
    Ne.symm h01, Ne.symm h02, Ne.symm h12, h0, h1, h2, fun i => (h0 i).symm,
    fun i => (h1 i).symm, fun i => (h2 i).symm, ht.eq_iff]

private theorem finiteTail43 (r m : ℕ) (c s : ℝ) : (tailSet r m c s).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin (r - 1) => Set.finite_le_nat ⌈s * m⌉₊)).subset
  intro v hv i
  have hsum : v i ≤ absV (r := r) v :=
    Finset.single_le_sum (f := v) (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
  exact hsum.trans hv.2

private theorem finiteSpace43 (F : Type*) [Field F] (A K r m : ℕ) (c s : ℝ) :
    Module.Finite F (interpSpace F A K r m c s) := by
  classical
  letI : Fintype (tailSet r m c s) := (finiteTail43 r m c s).fintype
  let f (t : Fin (m * A + 1) × Fin (Bdeg m A K + 1) × Fin (m + 1) × ↥(tailSet r m c s)) :=
    interpMonomial (F := F) (r := r) t.1 t.2.1 t.2.2.1 t.2.2.2.val
  unfold interpSpace
  apply Module.Finite.span_of_finite
  apply (Set.finite_range f).subset
  rintro _ ⟨a, b, d, v, hv, hd, hB, hw, rfl⟩
  exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨d, by omega⟩, ⟨v, hv⟩), rfl⟩

private theorem box43 (F : Type*) [Field F] (A K r m P N : ℕ) (c s : ℝ) (hr : 1 ≤ r)
    (hadm : ∀ (a : Fin P) (b d : Fin N) (v : ↥(tailSet r m c s)),
      d.val ≤ m ∧ b.val + d.val + absV (r := r) v.val ≤ Bdeg m A K ∧
      a.val + (K - 1) * (b.val + d.val + absV (r := r) v.val) < m * A) :
    P * (N * (N * (tailSet r m c s).ncard)) ≤ Module.finrank F (interpSpace F A K r m c s) := by
  classical
  letI : Fintype (tailSet r m c s) := (finiteTail43 r m c s).fintype
  letI : Module.Finite F (interpSpace F A K r m c s) := finiteSpace43 F A K r m c s
  let I := Fin P × Fin N × Fin N × ↥(tailSet r m c s)
  let forget (t : I) : Params43 r := (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val)
  have hf : Function.Injective forget := by
    rintro ⟨a, b, d, v⟩ ⟨a', b', d', v'⟩ he
    change (a, b, d, v) = (a', b', d', v')
    simpa only [forget, Prod.mk.injEq, Fin.val_inj, Subtype.coe_inj] using he
  let f (t : I) : interpSpace F A K r m c s :=
    ⟨interpMonomial (F := F) (r := r) t.1 t.2.1 t.2.2.1 t.2.2.2.val, by
      obtain ⟨hd, hB, hw⟩ := hadm t.1 t.2.1 t.2.2.1 t.2.2.2
      apply Submodule.subset_span
      exact ⟨_, _, _, _, t.2.2.2.property, hd, hB, hw, rfl⟩⟩
  have hli : LinearIndependent F f := by
    apply LinearIndependent.of_comp (interpSpace F A K r m c s).subtype
    change LinearIndependent F (fun t : I => interpMonomial (F := F) (r := r)
      t.1 t.2.1 t.2.2.1 t.2.2.2.val)
    simp_rw [monomial43]
    exact (basisMonomials (Fin (r + 2)) F).linearIndependent.comp (exp43 r ∘ forget)
      ((exp43_injective r hr).comp hf)
  simpa only [I, Fintype.card_prod, Fintype.card_fin, Set.fintypeCard_eq_ncard] using
    hli.fintype_card_le_finrank

private theorem bound43 (F : Type) [Field F] (A K r m : ℕ) (c s u₀ : ℝ)
    (hr : 1 ≤ r) (hrK : r < K) (hs : 0 ≤ s) (hu : u₀ ≤ (A : ℝ) / ((K : ℝ) - 1))
    (hm : 2 ≤ min 1 (u₀ - s) * m) :
    min 1 (u₀ - s) ^ 3 / 8192 * ((tailSet r m c s).ncard : ℝ) * ((K : ℝ) - 1) * (m : ℝ) ^ 3 ≤
      (Module.finrank F (interpSpace F A K r m c s) : ℝ) := by
  let δ := min 1 (u₀ - s)
  let x : ℝ := δ * m
  let k : ℝ := (K : ℝ) - 1
  let P := ⌈k * x / 8⌉₊
  let N := ⌈x / 8⌉₊
  have hK : 1 < K := by omega
  have hk : 0 < k := by dsimp [k]; exact sub_pos.mpr (by exact_mod_cast hK)
  have hcast : ((K - 1 : ℕ) : ℝ) = k := by
    simpa [k] using (Nat.cast_sub (R := ℝ) (show 1 ≤ K by omega))
  have hx : 2 ≤ x := hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hxle : x ≤ m := by
    simpa [x, δ] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (u₀ - s)) hm0
  have hgap : x ≤ (u₀ - s) * m :=
    mul_le_mul_of_nonneg_right (min_le_right 1 (u₀ - s)) hm0
  have hbudget : k * (u₀ * m) ≤ (m : ℝ) * A := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp hu) hm0
    linarith only [h]
  have hbox := box43 F A K r m P N c s hr (by
    intro a b d v
    have ha : (a.val : ℝ) < k * x / 8 := Nat.lt_ceil.mp a.isLt
    have hb : (b.val : ℝ) < x / 8 := Nat.lt_ceil.mp b.isLt
    have hd : (d.val : ℝ) < x / 8 := Nat.lt_ceil.mp d.isLt
    have hv : absV (r := r) v.val ≤ ⌈s * m⌉₊ := v.property.2
    have hvr : (absV (r := r) v.val : ℝ) < s * m + 1 := by
      exact lt_of_le_of_lt (by exact_mod_cast hv) (Nat.ceil_lt_add_one (mul_nonneg hs hm0))
    let y := b.val + d.val + absV (r := r) v.val
    have hy : (y : ℝ) = (b.val : ℝ) + d.val + absV (r := r) v.val := by simp [y]
    have hy' : (y : ℝ) + x / 8 ≤ u₀ * m := by
      linarith only [hy, hb, hd, hvr, hx, hgap]
    have hw : (a.val : ℝ) + k * y < (m : ℝ) * A := by
      have h := mul_le_mul_of_nonneg_left hy' hk.le
      linarith only [ha, h, hbudget]
    refine ⟨?_, ?_, ?_⟩
    · have : (d.val : ℝ) ≤ m := by linarith only [hd, hxle, hm0]
      exact_mod_cast this
    · have hless : (y : ℝ) < (m * A : ℝ) / k := (lt_div_iff₀ hk).mpr (by
        have ha0 := Nat.cast_nonneg (α := ℝ) a.val
        linarith only [hw, ha0])
      have hceil := hless.le.trans (Nat.le_ceil ((m * A : ℝ) / k))
      change y ≤ ⌈(m * A : ℝ) / k⌉₊
      exact_mod_cast hceil
    · change a.val + (K - 1) * y < m * A
      rw [← hcast] at hw
      exact_mod_cast hw)
  let T := (tailSet r m c s).ncard
  have hn : x / 8 ≤ (N : ℝ) := Nat.le_ceil _
  have hp : k * x / 8 ≤ (P : ℝ) := Nat.le_ceil _
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hside : 0 ≤ x / 8 := by linarith only [hx]
  have hwide : 0 ≤ k * x / 8 := by positivity
  have hcount : k * x / 8 * (x / 8 * (x / 8 * T)) ≤ (P : ℝ) * (N * (N * (T : ℝ))) := by
    gcongr
  have hdim : (P : ℝ) * (N * (N * (T : ℝ))) ≤ Module.finrank F (interpSpace F A K r m c s) := by
    exact_mod_cast hbox
  change δ ^ 3 / 8192 * (T : ℝ) * k * (m : ℝ) ^ 3 ≤ _
  calc
    _ = (k * x / 8 * (x / 8 * (x / 8 * T))) / 16 := by dsimp only [x]; ring
    _ ≤ k * x / 8 * (x / 8 * (x / 8 * T)) := by
      have h := mul_nonneg hwide (mul_nonneg hside (mul_nonneg hside hT))
      linarith only [h]
    _ ≤ _ := hcount.trans hdim

/-- Lemma 4.3, the dimension lower bound and its uniform-in-m consequence. -/
theorem _root_.solution :
    (∀ (F : Type) [Field F] (A K r m : ℕ) (c s u₀ : ℝ), 1 ≤ r → r < K → K ≤ A → 1 < u₀ →
      1 < c → c < s → s < u₀ → u₀ ≤ (A : ℝ) / ((K : ℝ) - 1) → 2 ≤ min 1 (u₀ - s) * m →
      min 1 (u₀ - s) ^ 3 / 8192 * ((tailSet r m c s).ncard : ℝ) * ((K : ℝ) - 1) * (m : ℝ) ^ 3 ≤
        (Module.finrank F (interpSpace F A K r m c s) : ℝ)) ∧
    (∃ κ : ℝ, 0 < κ ∧ ∀ u₀ s : ℝ, 1 < s → s < u₀ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ (F : Type) [Field F] (A K r : ℕ) (c : ℝ), 1 ≤ r → r < K → K ≤ A → 1 < c → c < s →
        u₀ ≤ (A : ℝ) / ((K : ℝ) - 1) →
        κ * min 1 (u₀ - s) ^ 3 * ((tailSet r m c s).ncard : ℝ) * ((K : ℝ) - 1) * (m : ℝ) ^ 3 ≤
          (Module.finrank F (interpSpace F A K r m c s) : ℝ)) := by
  constructor
  · intro F _ A K r m c s u₀ hr hrK _ _ hc hcs _ hu hm
    exact bound43 F A K r m c s u₀ hr hrK (by linarith) hu hm
  · refine ⟨1 / 8192, by norm_num, ?_⟩
    intro u₀ s hs hsu
    let δ := min 1 (u₀ - s)
    have hδ : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hsu)
    refine ⟨⌈2 / δ⌉₊, ?_⟩
    intro m hm F _ A K r c hr hrK _ _ _ hu
    have hthreshold : 2 / δ ≤ (m : ℝ) := Nat.ceil_le.mp hm
    have hm' : 2 ≤ δ * m := by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp hthreshold
    simpa only [div_eq_mul_inv, one_mul, mul_comm (8192 : ℝ)⁻¹] using
      bound43 F A K r m c s u₀ hr hrK (by linarith) hu hm'

end RSCapacity
