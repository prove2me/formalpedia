-- Prove2me | solution 1 for AbelianCayleySC.Subexp.sweep_le_three_beta
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:31:24.248929+00:00
-- url     : https://prove2.me/submissions/4cfa68df-a4bf-46b0-b18e-8a57f757ae53

import Mathlib
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley

open Finset AbelianCayleySC.Subexp

namespace Prop42Aux

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

lemma modDist_eq (m r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ m) : modDist m r = min r (m - r) := by
  unfold modDist
  have hbdd : BddBelow (Set.range fun k : ℤ => |r - (k : ℝ) * m|) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact abs_nonneg _
  apply le_antisymm
  · rcases le_total r (m - r) with h | h
    · rw [min_eq_left h]
      refine (ciInf_le hbdd (0 : ℤ)).trans_eq ?_
      simp [abs_of_nonneg h0]
    · rw [min_eq_right h]
      refine (ciInf_le hbdd (1 : ℤ)).trans_eq ?_
      simp only [Int.cast_one, one_mul]
      rw [abs_of_nonpos (by linarith)]
      ring
  · apply le_ciInf
    intro k
    have hm : 0 ≤ m := by linarith
    rcases le_or_gt k 0 with hk | hk
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      have : (k : ℝ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk' hm
      calc min r (m - r) ≤ r := min_le_left _ _
        _ ≤ r - k * m := by linarith
        _ ≤ |r - k * m| := le_abs_self _
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : m ≤ k * m := by nlinarith
      calc min r (m - r) ≤ m - r := min_le_right _ _
        _ ≤ -(r - k * m) := by linarith
        _ ≤ |r - k * m| := neg_le_abs _

/-- The primitive `m`-th root of unity `exp(2πi/m)`. -/
noncomputable def zeta (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

lemma exp_eq_zeta_pow (m j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) = zeta m ^ j := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

section
variable (χ : AddChar Γ ℂ) (hm : orderOf χ ≠ 0)
include hm

lemma prim : IsPrimitiveRoot (zeta (orderOf χ)) (orderOf χ) :=
  Complex.isPrimitiveRoot_exp _ hm

lemma eta_spec (x : Γ) :
    charEta χ x < orderOf χ ∧ χ x = zeta (orderOf χ) ^ charEta χ x := by
  have hpow : χ x ^ orderOf χ = 1 := by
    rw [← AddChar.pow_apply, pow_orderOf_eq_one]
    rfl
  have : NeZero (orderOf χ) := ⟨hm⟩
  obtain ⟨i, hi, hζ⟩ := (prim χ hm).eq_pow_of_pow_eq_one hpow
  have hex : ∃ j : Fin (orderOf χ),
      χ x = Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (orderOf χ : ℂ)) :=
    ⟨⟨i, hi⟩, by rw [exp_eq_zeta_pow, hζ]⟩
  unfold charEta
  rw [dif_pos hex]
  have := Classical.choose_spec hex
  exact ⟨(Classical.choose hex).isLt, this.trans (exp_eq_zeta_pow _ _)⟩

lemma eta_unique (x : Γ) (a : ℕ) (ha : a < orderOf χ) (hx : χ x = zeta (orderOf χ) ^ a) :
    charEta χ x = a := by
  obtain ⟨h1, h2⟩ := eta_spec χ hm x
  exact (prim χ hm).pow_inj h1 ha (h2.symm.trans hx)

lemma eta_add (x y : Γ) : charEta χ (x + y) = (charEta χ x + charEta χ y) % orderOf χ := by
  apply eta_unique χ hm _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  rw [AddChar.map_add_eq_mul, (eta_spec χ hm x).2, (eta_spec χ hm y).2, ← pow_add]
  conv_lhs => rw [← Nat.mod_add_div (charEta χ x + charEta χ y) (orderOf χ)]
  rw [pow_add, pow_mul, (prim χ hm).pow_eq_one, one_pow, mul_one]

lemma eta_zero : charEta χ 0 = 0 :=
  eta_unique χ hm _ _ (Nat.pos_of_ne_zero hm) (by simp)

lemma mem_sweep (x : Γ) : x ∈ sweep χ ↔ charEta χ x < orderOf χ / 2 := by
  unfold sweep
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [exp_eq_zeta_pow] at hx
    rw [eta_unique χ hm x j (by omega) hx]
    exact hj
  · intro h
    exact ⟨_, h, by rw [exp_eq_zeta_pow]; exact (eta_spec χ hm x).2⟩

/-- `η_χ` as a homomorphism to `ZMod m`. -/
noncomputable def etaHom : Γ →+ ZMod (orderOf χ) where
  toFun x := (charEta χ x : ZMod (orderOf χ))
  map_zero' := by rw [eta_zero χ hm]; simp
  map_add' x y := by rw [eta_add χ hm]; simp [ZMod.natCast_mod]

lemma eta_surj (j : ℕ) (hj : j < orderOf χ) : ∃ x, charEta χ x = j := by
  have : NeZero (orderOf χ) := ⟨hm⟩
  set H := (etaHom χ hm).range with hH
  have hc : ∀ x, (Nat.card H) • (etaHom χ hm x) = 0 := fun x => by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨_, x, rfl⟩)
    exact congrArg Subtype.val this
  have hpow : χ ^ Nat.card H = 1 := by
    ext x
    rw [AddChar.pow_apply, AddChar.one_apply, (eta_spec χ hm x).2, ← pow_mul,
      (prim χ hm).pow_eq_one_iff_dvd]
    have := hc x
    simp only [etaHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul] at this
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at this
    rwa [mul_comm]
  have hdvd : orderOf χ ∣ Nat.card H := orderOf_dvd_of_pow_eq_one hpow
  have hle : Nat.card H ≤ orderOf χ := by
    have := Nat.card_le_card_of_injective _ (Subtype.coe_injective (p := (· ∈ H)))
    rwa [Nat.card_zmod] at this
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hcard : Nat.card H = Nat.card (ZMod (orderOf χ)) := by
    rw [Nat.card_zmod]; exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  have htop : H = ⊤ := (AddSubgroup.card_eq_iff_eq_top H).1 hcard
  obtain ⟨x, hx⟩ : (j : ZMod (orderOf χ)) ∈ H := htop ▸ AddSubgroup.mem_top _
  refine ⟨x, ?_⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hx
  rwa [Nat.mod_eq_of_lt (eta_spec χ hm x).1, Nat.mod_eq_of_lt hj] at this

lemma fibre_card (j : ℕ) (hj : j < orderOf χ) :
    (univ.filter (fun x => charEta χ x = j)).card =
      (univ.filter (fun x => charEta χ x = 0)).card := by
  obtain ⟨y, hy⟩ := eta_surj χ hm j hj
  have hpos := Nat.pos_of_ne_zero hm
  refine card_nbij' (fun x => x - y) (fun x => x + y) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    have h1 := eta_add χ hm (x - y) y
    rw [sub_add_cancel, hx, hy] at h1
    have h2 := (eta_spec χ hm (x - y)).1
    rcases lt_or_ge (charEta χ (x - y) + j) (orderOf χ) with h | h
    · rw [Nat.mod_eq_of_lt h] at h1; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [eta_add χ hm, hx, hy, zero_add, Nat.mod_eq_of_lt hj]
  · intro x _; simp
  · intro x _; simp

lemma card_filter_eta (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (charEta χ x))).card =
      (univ.filter (fun x => charEta χ x = 0)).card *
        ((range (orderOf χ)).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := charEta χ) (t := range (orderOf χ))
    (fun x _ => mem_range.2 (eta_spec χ hm x).1)]
  rw [card_eq_sum_ones ((range (orderOf χ)).filter P), mul_sum, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  by_cases hP : P j
  · rw [if_pos hP, mul_one, ← fibre_card χ hm j hj']
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hP, h⟩
  · rw [if_neg hP, card_eq_zero]
    ext x
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro h1 h2
    exact hP (h2 ▸ h1)

end

lemma count_interval (m r : ℕ) (hr : r < m) :
    ((range m).filter (fun j => j < m / 2 ∧ ¬ (j + r) % m < m / 2)).card = min r (m - r) := by
  have : (range m).filter (fun j => j < m / 2 ∧ ¬ (j + r) % m < m / 2) =
      Ico (m / 2 - r) (min (m / 2) (m - r)) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases hjm : j < m
    · rcases lt_or_ge (j + r) m with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    · constructor <;> intro h <;> omega
  rw [this, Nat.card_Ico]
  omega

lemma edgeBoundary_eq (S Q : Finset Γ) :
    edgeBoundary (cayAdj S) Q = ∑ s ∈ S, (Q.filter (fun x => x + s ∉ Q)).card := by
  rw [← card_sigma]
  unfold edgeBoundary
  refine card_nbij' (fun p => ⟨p.2 - p.1, p.1⟩) (fun q => (q.2, q.2 + q.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter, mem_product, mem_compl] at hp
    rw [mem_coe, mem_sigma, mem_filter]
    exact ⟨hp.2, hp.1.1, by rw [add_sub_cancel]; exact hp.1.2⟩
  · intro q hq
    rw [mem_coe, mem_sigma, mem_filter] at hq
    rw [mem_coe, mem_filter, mem_product, mem_compl]
    exact ⟨⟨hq.2.1, hq.2.2⟩, by show _ - _ ∈ S; rw [add_sub_cancel_left]; exact hq.1⟩
  · intro p _; simp
  · intro q _; simp

end Prop42Aux

open Prop42Aux in
theorem prop42 {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) (χ : AddChar Γ ℂ) (hχ : χ ≠ 1) :
    conductanceSet (cayAdj S) S.card (sweep χ) =
      (1 / ((orderOf χ / 2 : ℕ) : ℝ)) *
        ((1 / (S.card : ℝ)) * ∑ s ∈ S, modDist (orderOf χ : ℝ) (charEta χ s : ℝ)) := by
  set m := orderOf χ with hmdef
  have hpowc : χ ^ Fintype.card Γ = 1 := by
    ext x
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      AddChar.one_apply]
  have hm : m ≠ 0 := by
    intro h0
    have := orderOf_dvd_of_pow_eq_one hpowc
    rw [← hmdef, h0, zero_dvd_iff] at this
    exact Fintype.card_ne_zero this
  have hm1 : m ≠ 1 := fun h => hχ (orderOf_eq_one_iff.1 h)
  have hm2 : 2 ≤ m := by omega
  set c := (univ.filter (fun x => charEta χ x = 0)).card with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    apply Finset.card_ne_zero_of_mem (a := 0)
    simp [eta_zero χ hm]
  have hQ : sweep χ = univ.filter (fun x => charEta χ x < m / 2) := by
    ext x; simp [mem_sweep χ hm x, hmdef]
  have hQcard : (sweep χ).card = c * (m / 2) := by
    rw [hQ, card_filter_eta χ hm (· < m / 2)]
    congr 1
    have : (range m).filter (· < m / 2) = range (m / 2) := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have hs : ∀ s ∈ S, ((sweep χ).filter (fun x => x + s ∉ sweep χ)).card =
      c * min (charEta χ s) (m - charEta χ s) := by
    intro s _
    have : (sweep χ).filter (fun x => x + s ∉ sweep χ) = univ.filter
        (fun x => (fun j => j < m / 2 ∧ ¬ (j + charEta χ s) % m < m / 2) (charEta χ x)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_sweep χ hm, eta_add χ hm, hmdef]
    rw [this]
    refine (card_filter_eta χ hm (fun j => j < m / 2 ∧ ¬ (j + charEta χ s) % m < m / 2)).trans ?_
    rw [← hmdef, count_interval m _ (eta_spec χ hm s).1]
  have hmod : ∀ s ∈ S, modDist (m : ℝ) (charEta χ s : ℝ) =
      ((min (charEta χ s) (m - charEta χ s) : ℕ) : ℝ) := by
    intro s _
    have h1 := (eta_spec χ hm s).1
    rw [modDist_eq _ _ (Nat.cast_nonneg _) (by exact_mod_cast h1.le), Nat.cast_min,
      Nat.cast_sub h1.le]
  unfold conductanceSet
  rw [edgeBoundary_eq, sum_congr rfl hs, hQcard, sum_congr rfl hmod, ← mul_sum]
  have hh : ((m / 2 : ℕ) : ℝ) ≠ 0 := by
    have : m / 2 ≠ 0 := by omega
    exact_mod_cast this
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · simp [h0]
  have hS' : (S.card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  push_cast
  field_simp

theorem solution {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) (χ : AddChar Γ ℂ) (hχ : χ ≠ 1) :
    conductanceSet (cayAdj S) S.card (sweep χ) ≤ 3 * charBeta S χ := by
  rw [prop42 S hS χ hχ]
  unfold charBeta
  set m := orderOf χ with hmdef
  have hpowc : χ ^ Fintype.card Γ = 1 := by
    ext x
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      AddChar.one_apply]
  have hm : m ≠ 0 := by
    intro h0
    have := orderOf_dvd_of_pow_eq_one hpowc
    rw [← hmdef, h0, zero_dvd_iff] at this
    exact Fintype.card_ne_zero this
  have hm1 : m ≠ 1 := fun h => hχ (orderOf_eq_one_iff.1 h)
  have hle : m ≤ 3 * (m / 2) := by omega
  have hh : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by
    have : 0 < m / 2 := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hle' : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hle
  set D := ∑ s ∈ S, modDist (m : ℝ) (charEta χ s : ℝ) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun s _ => Real.iInf_nonneg fun k => abs_nonneg _
  have hn : 0 ≤ 1 / (S.card : ℝ) := by positivity
  rw [← sum_div, ← hD]
  have key : 1 / ((m / 2 : ℕ) : ℝ) ≤ 3 / (m : ℝ) := by
    rw [div_le_div_iff₀ hh hmpos]; linarith
  calc 1 / ((m / 2 : ℕ) : ℝ) * (1 / (S.card : ℝ) * D)
      ≤ 3 / (m : ℝ) * (1 / (S.card : ℝ) * D) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg hn hD0)
    _ = 3 * (1 / (S.card : ℝ) * (D / (m : ℝ))) := by ring
