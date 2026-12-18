-- Prove2me | solution 1 for QCatCVQC.lemma_2
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T00:38:54.017359+00:00
-- url     : https://prove2.me/submissions/d12ddc6b-c117-4889-bf34-d5e025d5f31e

import Mathlib
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace L2

/-- The gate permutations: `I`, `X` (flip), `CNOT` (control wire 0, target wire 1). -/
def ar : Fin 3 → ℕ := fun i => if i = 2 then 2 else 1

def sg (i : Fin 3) (y : Fin (ar i) → Bool) : Fin (ar i) → Bool :=
  fun j => if i = 1 then !(y j)
    else if i = 2 ∧ j.val = 1 then xor (y j) (if h : 0 < ar i then y ⟨0, h⟩ else false)
    else y j

lemma sg_invol (i : Fin 3) (y : Fin (ar i) → Bool) : sg i (sg i y) = y := by
  funext j
  unfold sg
  by_cases h1 : i = 1
  · simp [h1]
  · by_cases h2 : i = 2 ∧ j.val = 1
    · have h0 : 0 < ar i := by
        rw [h2.1]; decide
      have hne : (⟨0, h0⟩ : Fin (ar i)) ≠ j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [h1, if_false, h2, and_self, if_true, dif_pos h0]
      have : ¬ (i = 2 ∧ (0 : ℕ) = 1) := by omega
      simp [this]
    · simp [h1, h2]

def gm (i : Fin 3) : Matrix (Fin (ar i) → Bool) (Fin (ar i) → Bool) ℂ :=
  Matrix.of fun y y' => if y = sg i y' then 1 else 0

lemma gm_symm (i : Fin 3) : (gm i)ᴴ = gm i := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, gm, Matrix.of_apply]
  have : (y' = sg i y) ↔ (y = sg i y') := by
    constructor
    · intro h; rw [h, sg_invol]
    · intro h; rw [h, sg_invol]
  by_cases h : y = sg i y'
  · rw [if_pos (this.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; simp

lemma gm_sq (i : Fin 3) : gm i * gm i = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, gm, Matrix.of_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (sg i y')]
  · simp [sg_invol]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

def G0 : GateSet where
  k := 3
  arity := ar
  mat := gm
  mat_unitary := fun i => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gm_symm, gm_sq]
  gI := 0
  gX := 1
  gCNOT := 2
  arity_gI := by decide
  arity_gX := by decide
  arity_gCNOT := by decide
  mat_gI := by
    ext y y'
    simp only [gm, Matrix.of_apply, Matrix.one_apply]
    have : sg 0 y' = y' := by funext j; simp [sg]
    rw [this]
  mat_gX := by
    intro y y'
    simp only [gm, Matrix.of_apply]
    congr 1
    apply propext
    constructor
    · intro h j; rw [h]; simp [sg]
    · intro h; funext j; rw [h j]; simp [sg]
  mat_gCNOT := by
    intro c t hc ht y y'
    simp only [gm, Matrix.of_apply]
    have h0 : 0 < ar 2 := by decide
    have hc' : c = ⟨0, h0⟩ := Fin.ext hc
    congr 1
    apply propext
    constructor
    · intro h
      constructor
      · rw [h]; simp [sg, hc]
      · rw [h]; simp only [sg]; simp [ht, dif_pos h0, hc']
    · rintro ⟨h1, h2⟩
      funext j
      simp only [sg]
      have hj : j.val = 0 ∨ j.val = 1 := by
        have := j.2; simp [ar] at this; omega
      rcases hj with hj | hj
      · have : j = c := Fin.ext (by rw [hj, hc])
        subst this
        simp [hj, h1]
      · have : j = t := Fin.ext (by rw [hj, ht])
        subst this
        simp [hj, h2, dif_pos h0, hc']
  adj := id
  arity_adj := fun i => rfl
  mat_adj := fun i => by
    simp only [id]
    rw [gm_symm]
    ext y y'
    simp

/-- A trivial dual-mode trapdoor family over `G0` with all lengths `0` and no good recovery key. -/
def F0 : DMTF G0 where
  N := fun _ => 0
  scoins := fun _ => 0
  ppLen := fun _ => 0
  tdLen := fun _ => 0
  setup := fun _ _ _ => (default, default)
  rlen := fun _ => 0
  ylen := fun _ => 0
  f := fun _ _ _ _ => default
  pmass := fun _ _ _ => 1
  ext := fun _ _ _ => none
  recW := fun _ => 0
  recover := fun _ _ _ => []
  prepW := fun _ _ => 0
  prep := fun _ _ _ => []
  τ := fun _ => 0
  β := fun _ => 0
  νrec := fun _ => 0
  νinj := fun _ => 0
  goodRec := fun _ _ => False
  goodInj := fun _ _ => False

/-- The trace norm is nonnegative for every matrix. -/
lemma tn_nonneg_all {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : 0 ≤ traceNorm X := by
  unfold traceNorm
  have hM : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  rw [hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  have hu : star (hM.eigenvectorUnitary : Matrix ι ι ℂ) * (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  rw [hu, one_mul]
  simp only [Matrix.trace_diagonal, Function.comp_apply, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => by simp [Real.sqrt_nonneg])

lemma filter_false_card {α : Type} [Fintype α] (p : α → Prop) {inst : DecidablePred p}
    (hp : ∀ a, ¬ p a) : (@Finset.filter α p inst Finset.univ).card = 0 := by
  rw [Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem (fun a ha => hp a (Finset.mem_filter.mp ha).2)

lemma halfDiamond_nonneg {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ₁ Φ₂ : Superop ι κ) : 0 ≤ halfDiamond Φ₁ Φ₂ := by
  unfold halfDiamond
  apply Real.sSup_nonneg
  rintro d ⟨ρ, _, rfl⟩
  unfold traceDist
  have := tn_nonneg_all (tensorId ι Φ₁ ρ - tensorId ι Φ₂ ρ)
  linarith

end L2

theorem solution : ¬ (∀ {G : GateSet} (F : DMTF G) (l : ℕ) (A : Type) [Fintype A] [DecidableEq A]
    (hp : ∀ pp r, 0 ≤ F.pmass l pp r) (hsum : ∀ pp, ∑ r, F.pmass l pp r = 1)
    (hw : F.N l + F.rlen l ≤ F.recW l)
    (Ux : QCatCVQC.Bits (F.N l) → Matrix A A ℂ) (hU : ∀ x, Ux x ∈ Matrix.unitaryGroup A ℂ),
    (∀ (pp : QCatCVQC.Bits (F.ppLen l)) (td : QCatCVQC.Bits (F.tdLen l)),
      halfDiamond (F.l2Chan l pp td Ux) (conjBy (ctrlU Ux)) ≤ F.avgErr l pp td) ∧
    (∀ (pp : QCatCVQC.Bits (F.ppLen l)) (td : QCatCVQC.Bits (F.tdLen l)) (κ : Type) [Fintype κ] [DecidableEq κ]
      (Φ : Superop (A × QCatCVQC.Bits (F.N l)) κ), IsChannel Φ →
      halfDiamond (fun ρ => Φ (F.l2Chan l pp td Ux ρ)) (fun ρ => Φ (conjBy (ctrlU Ux) ρ)) ≤
        F.avgErr l pp td) ∧
    (∀ (pp : QCatCVQC.Bits (F.ppLen l)) (td : QCatCVQC.Bits (F.tdLen l)) (τ β : ℝ), 0 ≤ τ →
      (∀ (B : Type) [Fintype B] [DecidableEq B] (ψ : QCatCVQC.Bits (F.N l) × B → ℂ), IsUnitVec ψ →
        (∑ y, if τ < traceDist (F.recovered l pp td ψ y) (proj ψ)
          then (star (F.expVec l pp ψ y) ⬝ᵥ F.expVec l pp ψ y).re else 0) ≤ β) →
      F.avgErr l pp td ≤ τ + β) ∧
    (∀ D ν : ℝ, (∀ key, F.goodRec l key → F.avgErr l key.1 key.2 ≤ D) →
      1 - ν ≤ F.setupProb l false (F.goodRec l) →
      halfDiamond (fun ρ => ∑ c : QCatCVQC.Bits (F.scoins l), (1 / 2 ^ F.scoins l : ℂ) •
          F.l2Chan l (F.setup l false c).1 (F.setup l false c).2 Ux ρ)
        (conjBy (ctrlU Ux)) ≤ D + ν)) := by
  intro h
  have hp : ∀ pp r, 0 ≤ L2.F0.pmass 0 pp r := fun _ _ => zero_le_one
  have hsum : ∀ pp, ∑ r, L2.F0.pmass 0 pp r = 1 := by
    intro pp
    show ∑ r : QCatCVQC.Bits 0, (1 : ℝ) = 1
    simp
  have hw : L2.F0.N 0 + L2.F0.rlen 0 ≤ L2.F0.recW 0 := le_refl 0
  have hU : ∀ x : QCatCVQC.Bits (L2.F0.N 0), (fun _ => (1 : Matrix Unit Unit ℂ)) x ∈
      Matrix.unitaryGroup Unit ℂ := fun _ => one_mem _
  have h4 := (h L2.F0 0 Unit hp hsum hw (fun _ => (1 : Matrix Unit Unit ℂ)) hU).2.2.2 (-2) 1
    (fun key hk => hk.elim) (by
      have : L2.F0.setupProb 0 false (L2.F0.goodRec 0) = 0 := by
        unfold DMTF.setupProb
        rw [L2.filter_false_card (fun c => L2.F0.goodRec 0 (L2.F0.setup 0 false c)) (fun c h => h)]
        simp
      rw [this]; norm_num)
  have h0 := L2.halfDiamond_nonneg
    (fun ρ => ∑ c : QCatCVQC.Bits (L2.F0.scoins 0), (1 / 2 ^ L2.F0.scoins 0 : ℂ) •
      L2.F0.l2Chan 0 (L2.F0.setup 0 false c).1 (L2.F0.setup 0 false c).2
        (fun _ => (1 : Matrix Unit Unit ℂ)) ρ)
    (conjBy (ctrlU (fun _ => (1 : Matrix Unit Unit ℂ))))
  linarith
