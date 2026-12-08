-- Prove2me | solution 1 for LinSysAmp.proposition_4_8_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:18:26.873112+00:00
-- url     : https://prove2.me/submissions/81168f49-5141-479e-8302-696c769630eb

import Mathlib
import Definitions.hex_e8.hex_da.Def_LinSysAmp_MarkovNotions
import Definitions.hex_8a.hex_bd.Def_LinSysAmp_rankUpdate
import Theorems.hex_ea.hex_fa.Thm_LinSysAmp_lemma_4_5_spectral

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace LS48
open LinSysAmp

section core
variable {Ω : Type*} [Fintype Ω]

lemma applyK_add (K : Ω → Ω → ℝ) (a b : Ω → ℝ) (t : ℝ) (x : Ω) :
    applyK K (fun y => a y + t * b y) x = applyK K a x + t * applyK K b x := by
  unfold applyK
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma form_symm (K : Ω → Ω → ℝ) (hsym : IsReversibleUnif K) (a b : Ω → ℝ) :
    ∑ x, a x * applyK K b x = ∑ x, b x * applyK K a x := by
  unfold applyK
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hsym y x]; ring

/-- Cauchy–Schwarz for a PSD symmetric kernel -/
lemma form_cs (K : Ω → Ω → ℝ) (hsym : IsReversibleUnif K) (hpsd : IsPSDUnif K) (a b : Ω → ℝ) :
    (∑ x, a x * applyK K b x) ^ 2 ≤ (∑ x, a x * applyK K a x) * (∑ x, b x * applyK K b x) := by
  have h : ∀ t : ℝ, 0 ≤ (∑ x, b x * applyK K b x) * (t * t) + (2 * ∑ x, a x * applyK K b x) * t +
      ∑ x, a x * applyK K a x := by
    intro t
    have h1 := hpsd (fun y => a y + t * b y)
    have e : ∑ x, (a x + t * b x) * applyK K (fun y => a y + t * b y) x =
        (∑ x, b x * applyK K b x) * (t * t) + (2 * ∑ x, a x * applyK K b x) * t +
          ∑ x, a x * applyK K a x := by
      simp only [applyK_add]
      have e2 : ∀ x, (a x + t * b x) * (applyK K a x + t * applyK K b x) =
          t * t * (b x * applyK K b x) + t * (a x * applyK K b x) + t * (b x * applyK K a x) +
            a x * applyK K a x := fun x => by ring
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [form_symm K hsym b a]
      ring
    rw [e] at h1
    exact h1
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

lemma core [Nonempty Ω] (K : Ω → Ω → ℝ) (hsym : IsReversibleUnif K) (hpsd : IsPSDUnif K)
    (lam : ℝ) (hlam : SecondEigLe K lam) (hrow : ∀ x, ∑ y, K x y = 1)
    (h : Ω → ℝ) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    (Fintype.card Ω : ℝ)⁻¹ * ∑ x, applyK K h x = (Fintype.card Ω : ℝ)⁻¹ * ∑ x, h x ∧
    (Fintype.card Ω : ℝ)⁻¹ * ∑ x, (applyK K h x - (Fintype.card Ω : ℝ)⁻¹ * ∑ x, h x) ^ 2 ≤
      lam ^ 2 * ((Fintype.card Ω : ℝ)⁻¹ * ∑ x, h x) := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcol : ∀ y, ∑ x, K x y = 1 := fun y => by
    rw [← hrow y]; exact Finset.sum_congr rfl fun x _ => hsym x y
  have hsumK : ∀ a : Ω → ℝ, ∑ x, applyK K a x = ∑ y, a y := by
    intro a
    unfold applyK
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hcol y, one_mul]
  set mu : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ x, h x with hmu
  have hNmu : (Fintype.card Ω : ℝ) * mu = ∑ x, h x := by rw [hmu]; field_simp
  refine ⟨by rw [hsumK], ?_⟩
  set f : Ω → ℝ := fun x => h x - mu with hf
  have hf0 : ∑ x, f x = 0 := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hKf : ∀ x, applyK K f x = applyK K h x - mu := by
    intro x
    unfold applyK
    simp only [hf, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow x, one_mul]
  set g : Ω → ℝ := applyK K f with hg
  have hg0 : ∑ x, g x = 0 := by rw [hg, hsumK, hf0]
  have hcs := form_cs K hsym hpsd g f
  have e1 : ∑ x, g x * applyK K f x = ∑ x, g x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [hg]; ring
  rw [e1] at hcs
  have hgg := hlam g hg0
  have hff := hlam f hf0
  have hgg0 := hpsd g
  have hff0 := hpsd f
  have hG : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hF : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hmain : ∑ x, g x ^ 2 ≤ lam ^ 2 * ∑ x, f x ^ 2 := by
    rcases hG.eq_or_lt with h0' | hpos
    · rw [← h0']; exact mul_nonneg (sq_nonneg _) hF
    · have h2 : (∑ x, g x ^ 2) ^ 2 ≤ (lam * ∑ x, g x ^ 2) * (lam * ∑ x, f x ^ 2) :=
        hcs.trans (mul_le_mul hgg hff hff0 (hgg0.trans hgg))
      have h3 : (∑ x, g x ^ 2) * (∑ x, g x ^ 2) ≤ (∑ x, g x ^ 2) * (lam ^ 2 * ∑ x, f x ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left h3 hpos
  have hfb : ∑ x, f x ^ 2 ≤ (Fintype.card Ω : ℝ) * mu := by
    have e : ∑ x, f x ^ 2 = ∑ x, h x ^ 2 - (Fintype.card Ω : ℝ) * mu ^ 2 := by
      have : ∀ x, f x ^ 2 = h x ^ 2 - 2 * mu * h x + mu ^ 2 := fun x => by rw [hf]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hNmu]; ring
    have h2 : ∑ x, h x ^ 2 ≤ ∑ x, h x :=
      Finset.sum_le_sum fun x _ => by nlinarith [h0 x, h1 x]
    nlinarith [sq_nonneg mu]
  have e2 : ∑ x, (applyK K h x - mu) ^ 2 = ∑ x, g x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [hKf]
  rw [e2]
  have h5 : ∑ x, g x ^ 2 ≤ lam ^ 2 * ((Fintype.card Ω : ℝ) * mu) :=
    hmain.trans (mul_le_mul_of_nonneg_left hfb (sq_nonneg _))
  rw [inv_mul_le_iff₀ hN]
  linarith

end core
end LS48

namespace LS48
open LinSysAmp

section law
variable {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]

lemma law_apply (G : α → α → β) (y : β) :
    (((PMF.uniformOfFintype α).bind fun U => (PMF.uniformOfFintype α).bind fun V =>
        PMF.pure (G U V)) y).toReal =
      (((Fintype.card α : ℝ)) ^ 2)⁻¹ *
        ((Finset.univ.filter fun p : α × α => G p.1 p.2 = y).card : ℝ) := by
  have h : ((PMF.uniformOfFintype α).bind fun U => (PMF.uniformOfFintype α).bind fun V =>
        PMF.pure (G U V)) y =
      ((Fintype.card α : ENNReal))⁻¹ * ((Fintype.card α : ENNReal))⁻¹ *
        ((Finset.univ.filter fun p : α × α => G p.1 p.2 = y).card : ENNReal) := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype]
    simp only [← Finset.mul_sum]
    rw [mul_assoc]
    congr 2
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : G p.1 p.2 = y
    · simp [hp]
    · have : ¬ y = G p.1 p.2 := fun h' => hp h'.symm
      simp [hp, this]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, sq, mul_inv]

end law

section kk
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

local notation "Mnk" => Matrix (Fin n) (Fin k) F

/-- the outcome of an update -/
noncomputable def upd (U V : Mnk) : Option (Matrix (Fin n) (Fin n) F) :=
  if (1 + Vᵀ * U).det ≠ 0 then some (1 + U * Vᵀ) else none

lemma ud_eq : updateDist n k F = (PMF.uniformOfFintype Mnk).bind fun U =>
    (PMF.uniformOfFintype Mnk).bind fun V => PMF.pure (upd U V) := rfl

lemma ud_map_eq (φ : Option (Matrix (Fin n) (Fin n) F) → Option (Matrix (Fin n) (Fin n) F)) :
    (updateDist n k F).map φ = (PMF.uniformOfFintype Mnk).bind fun U =>
      (PMF.uniformOfFintype Mnk).bind fun V => PMF.pure (φ (upd U V)) := by
  rw [ud_eq]
  simp only [PMF.map_bind, PMF.pure_map]

/-- good pairs -/
noncomputable def good : Finset (Mnk × Mnk) :=
  Finset.univ.filter fun p : Mnk × Mnk => (1 + p.2ᵀ * p.1).det ≠ 0

lemma cMnk_pos : (0 : ℝ) < (Fintype.card Mnk : ℝ) := by exact_mod_cast Fintype.card_pos

lemma good_pos : 0 < (good (F := F) (n := n) (k := k)).card := by
  refine Finset.card_pos.mpr ⟨(0, 0), ?_⟩
  simp [good]

lemma one_sub_ek : 1 - ek n k F =
    (((Fintype.card Mnk : ℝ)) ^ 2)⁻¹ * ((good (F := F) (n := n) (k := k)).card : ℝ) := by
  unfold ek
  rw [ud_eq, law_apply]
  have hsplit : (Finset.univ.filter fun p : Mnk × Mnk => upd p.1 p.2 = none).card +
      (good (F := F) (n := n) (k := k)).card = Fintype.card Mnk ^ 2 := by
    have e : (Finset.univ.filter fun p : Mnk × Mnk => upd p.1 p.2 = none) =
        Finset.univ.filter fun p : Mnk × Mnk => ¬ (1 + p.2ᵀ * p.1).det ≠ 0 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd]
      by_cases hp : (1 + p.2ᵀ * p.1).det ≠ 0
      · simp [hp]
      · have hp' : (1 + p.2ᵀ * p.1).det = 0 := not_not.mp hp
        simp [hp']
    rw [e, add_comm, good, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_prod, sq]
  have hsplit' : ((Finset.univ.filter fun p : Mnk × Mnk => upd p.1 p.2 = none).card : ℝ) +
      ((good (F := F) (n := n) (k := k)).card : ℝ) = (Fintype.card Mnk : ℝ) ^ 2 := by
    exact_mod_cast hsplit
  have hc := cMnk_pos (F := F) (n := n) (k := k)
  have hc2 : (Fintype.card Mnk : ℝ) ^ 2 ≠ 0 := (pow_pos hc 2).ne'
  rw [← hsplit'] at hc2 ⊢
  field_simp
  ring

lemma one_sub_ek_pos : 0 < 1 - ek n k F := by
  rw [one_sub_ek]
  have hc := cMnk_pos (F := F) (n := n) (k := k)
  have hg : (0 : ℝ) < ((good (F := F) (n := n) (k := k)).card : ℝ) := by exact_mod_cast good_pos
  positivity

lemma Kk_eq (M M' : InvMat n F) : Kk n k F M M' =
    (((Fintype.card Mnk : ℝ)) ^ 2)⁻¹ *
      ((Finset.univ.filter fun p : Mnk × Mnk =>
        (upd p.1 p.2).map (fun R => R * M.1) = some M'.1).card : ℝ) / (1 - ek n k F) := by
  unfold Kk
  rw [ud_map_eq, law_apply]

lemma Kk_row (M : InvMat n F) : ∑ M' : InvMat n F, Kk n k F M M' = 1 := by
  simp only [Kk_eq]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
  have hcount : ∑ M' : InvMat n F, (Finset.univ.filter fun p : Mnk × Mnk =>
        (upd p.1 p.2).map (fun R => R * M.1) = some M'.1).card =
      (good (F := F) (n := n) (k := k)).card := by
    have hdet : ∀ p : Mnk × Mnk, (1 + p.2ᵀ * p.1).det ≠ 0 →
        ((1 + p.1 * p.2ᵀ) * M.1).det ≠ 0 := by
      intro p hp
      rw [Matrix.det_mul, Matrix.det_one_add_mul_comm]
      exact mul_ne_zero hp M.2
    let Fm : Mnk × Mnk → InvMat n F := fun p =>
      if hp : (1 + p.2ᵀ * p.1).det ≠ 0 then ⟨(1 + p.1 * p.2ᵀ) * M.1, hdet p hp⟩ else M
    rw [Finset.card_eq_sum_card_fiberwise (s := good (F := F) (n := n) (k := k))
      (t := (Finset.univ : Finset (InvMat n F))) (f := Fm) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun M' _ => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good]
    by_cases hp : (1 + p.2ᵀ * p.1).det ≠ 0
    · have hu : upd p.1 p.2 = some (1 + p.1 * p.2ᵀ) := if_pos hp
      have hF : Fm p = ⟨(1 + p.1 * p.2ᵀ) * M.1, hdet p hp⟩ := dif_pos hp
      rw [hu, hF]
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro h; exact ⟨hp, Subtype.ext h⟩
      · intro h; exact congrArg Subtype.val h.2
    · have hu : upd p.1 p.2 = none := if_neg hp
      rw [hu]
      simp [hp]
  rw [hcount, ← one_sub_ek]
  exact div_self one_sub_ek_pos.ne'

end kk
end LS48

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (h : InvMat n F → ℝ)
    (h0 : ∀ M, 0 ≤ h M) (h1 : ∀ M, h M ≤ 1) :
    let mu : ℝ := (Fintype.card (InvMat n F) : ℝ)⁻¹ * ∑ M, h M
    (Fintype.card (InvMat n F) : ℝ)⁻¹ * ∑ M, applyK (Kk n k F) h M = mu ∧
      (Fintype.card (InvMat n F) : ℝ)⁻¹ * ∑ M, (applyK (Kk n k F) h M - mu) ^ 2 ≤
        16 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ * mu ∧
      (0 < mu →
        ((Finset.univ.filter fun M => applyK (Kk n k F) h M < mu / 2).card : ℝ) /
            (Fintype.card (InvMat n F) : ℝ) ≤
          64 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ / mu) := by
  intro mu
  obtain ⟨hrev, hpsd, hsec, hlt⟩ := lemma_4_5_spectral (F := F) hk hkn
  haveI : Nonempty (InvMat n F) := ⟨⟨1, by simp⟩⟩
  have hN : (0 : ℝ) < (Fintype.card (InvMat n F) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨c1, c2⟩ := LS48.core (Kk n k F) hrev hpsd _ hsec LS48.Kk_row h h0 h1
  have hmu0 : 0 ≤ mu := mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun M _ => h0 M)
  set lam : ℝ := ((Fintype.card F : ℝ) ^ k)⁻¹ / (1 - ek n k F) with hlam
  have hlam0 : 0 ≤ lam :=
    div_nonneg (inv_nonneg.mpr (pow_pos hq _).le) LS48.one_sub_ek_pos.le
  have hlam2 : lam ^ 2 ≤ 16 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ := by
    have h2 : lam ^ 2 ≤ (4 * ((Fintype.card F : ℝ) ^ k)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hlam0 hlt.le 2
    have e : (4 * ((Fintype.card F : ℝ) ^ k)⁻¹) ^ 2 = 16 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm k 2]; norm_num
    rw [← e]; exact h2
  have hvar : (Fintype.card (InvMat n F) : ℝ)⁻¹ * ∑ M, (applyK (Kk n k F) h M - mu) ^ 2 ≤
      16 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ * mu :=
    c2.trans (mul_le_mul_of_nonneg_right hlam2 hmu0)
  refine ⟨c1, hvar, fun hmu => ?_⟩
  have hbad : ((Finset.univ.filter fun M => applyK (Kk n k F) h M < mu / 2).card : ℝ) *
      (mu / 2) ^ 2 ≤ ∑ M, (applyK (Kk n k F) h M - mu) ^ 2 := by
    calc ((Finset.univ.filter fun M => applyK (Kk n k F) h M < mu / 2).card : ℝ) * (mu / 2) ^ 2
        = ∑ M ∈ Finset.univ.filter (fun M => applyK (Kk n k F) h M < mu / 2), (mu / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ M ∈ Finset.univ.filter (fun M => applyK (Kk n k F) h M < mu / 2),
            (applyK (Kk n k F) h M - mu) ^ 2 := by
          refine Finset.sum_le_sum fun M hM => ?_
          have hM' := (Finset.mem_filter.mp hM).2
          nlinarith
      _ ≤ ∑ M, (applyK (Kk n k F) h M - mu) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun M _ _ => sq_nonneg _)
  rw [inv_mul_le_iff₀ hN] at hvar
  rw [div_le_div_iff₀ hN hmu]
  have hP : 0 ≤ ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ := inv_nonneg.mpr (pow_pos hq _).le
  have h3 : ((Finset.univ.filter fun M => applyK (Kk n k F) h M < mu / 2).card : ℝ) *
      (mu / 2) ^ 2 ≤ (Fintype.card (InvMat n F) : ℝ) *
        (16 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ * mu) := hbad.trans hvar
  have h4 : ((Finset.univ.filter fun M => applyK (Kk n k F) h M < mu / 2).card : ℝ) * mu * mu ≤
      64 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ * (Fintype.card (InvMat n F) : ℝ) * mu := by
    nlinarith
  exact le_of_mul_le_mul_right h4 hmu
