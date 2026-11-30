-- Prove2me | solution 1 for UnaryParityLifting.Exact.averaged_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:19.896681+00:00
-- url     : https://prove2.me/submissions/7400e696-3018-4e33-913e-36dda70062f6

import Mathlib
import Definitions.hex_45.hex_41.Def_UnaryParityLifting_Exact_averaging
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations
import Definitions.hex_81.hex_39.Def_UnaryParityLifting_Exact_affineIndicators
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff
import Theorems.hex_ec.hex_69.Thm_UnaryParityLifting_Exact_Aux_normalization_general
import Theorems.hex_57.hex_97.Thm_UnaryParityLifting_Exact_lifted_clause_image
import Theorems.hex_d0.hex_c0.Thm_UnaryParityLifting_Exact_affine_to_conical
import Theorems.hex_4f.hex_aa.Thm_UnaryParityLifting_Exact_averaging_properties
import Theorems.hex_6a.hex_c6.Thm_UnaryParityLifting_Exact_Aux_junta_representation
import Theorems.hex_53.hex_40.Thm_UnaryParityLifting_Exact_Aux_conical_combination
import Theorems.hex_30.hex_1c.Thm_UnaryParityLifting_Exact_Aux_conical_polynomial_basics
import Theorems.hex_4a.hex_a1.Thm_UnaryParityLifting_Exact_Aux_clause_polynomial_basics
import Theorems.hex_9c.hex_f0.Thm_UnaryParityLifting_Exact_Aux_spectralNorm_combination_le

open UnaryParityLifting.Exact

namespace AVC

/-! ### Multilinearity closure -/

theorem ml_add {V : Type*} {p q : MvPolynomial V ℝ} (hp : Multilinear p) (hq : Multilinear q) :
    Multilinear (p + q) := by
  classical
  intro d hd v
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  · exact hp d h v
  · exact hq d h v

theorem ml_neg {V : Type*} {p : MvPolynomial V ℝ} (hp : Multilinear p) : Multilinear (-p) := by
  intro d hd v
  rw [MvPolynomial.support_neg] at hd
  exact hp d hd v

theorem ml_sub {V : Type*} {p q : MvPolynomial V ℝ} (hp : Multilinear p) (hq : Multilinear q) :
    Multilinear (p - q) := by
  rw [sub_eq_add_neg]; exact ml_add hp (ml_neg hq)

theorem ml_Cmul {V : Type*} (a : ℝ) {p : MvPolynomial V ℝ} (hp : Multilinear p) :
    Multilinear (MvPolynomial.C a * p) := by
  intro d hd v
  rw [MvPolynomial.C_mul'] at hd
  exact hp d (MvPolynomial.support_smul hd) v

theorem ml_zero {V : Type*} : Multilinear (0 : MvPolynomial V ℝ) := by
  intro d hd; simp at hd

theorem ml_one {V : Type*} : Multilinear (1 : MvPolynomial V ℝ) := by
  classical
  intro d hd v
  have : d = 0 := by
    by_contra h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, if_neg (Ne.symm h)] at hd
    exact hd rfl
  simp [this]

theorem ml_sum {V ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V ℝ)
    (hf : ∀ i ∈ s, Multilinear (f i)) : Multilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ml_zero (V := V))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ml_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Averaging is linear -/

theorem avg_add {m N : ℕ} (g : (Fin m → Bool) → Bool) (f h : (Fin N × Fin m → Bool) → ℝ)
    (z : Fin N → Bool) :
    average g (fun X => f X + h X) z = average g f z + average g h z := by
  unfold average; rw [Finset.sum_add_distrib, add_div]

theorem avg_smul {m N : ℕ} (g : (Fin m → Bool) → Bool) (a : ℝ) (f : (Fin N × Fin m → Bool) → ℝ)
    (z : Fin N → Bool) :
    average g (fun X => a * f X) z = a * average g f z := by
  unfold average; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {m N : ℕ} {ι : Type*} (g : (Fin m → Bool) → Bool) (s : Finset ι)
    (f : ι → (Fin N × Fin m → Bool) → ℝ) (z : Fin N → Bool) :
    average g (fun X => ∑ i ∈ s, f i X) z = ∑ i ∈ s, average g (f i) z := by
  unfold average; rw [Finset.sum_comm, Finset.sum_div]

/-! ### Parity clauses are affine indicators -/

theorem zmod2_ne (a b : ZMod 2) : a ≠ b ↔ a = b + 1 := by
  revert a b; decide

def aff {V : Type*} [Fintype V] (B : ParityClause V) : AffineSubspace (ZMod 2) (V → ZMod 2) where
  carrier := {y | ∀ e ∈ B, ∑ v, e.coefficients v * y v = e.rhs + 1}
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3 e he
    have e1 := h1 e he
    have e2 := h2 e he
    have e3 := h3 e he
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : ∑ v, e.coefficients v * (c * (p1 v - p2 v) + p3 v) =
        c * ((∑ v, e.coefficients v * p1 v) - ∑ v, e.coefficients v * p2 v) +
          ∑ v, e.coefficients v * p3 v := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [this, e1, e2, e3]; ring

theorem parity_eq_aff {V : Type*} [Fintype V] [DecidableEq V] (B : ParityClause V) (x : V → Bool) :
    parityIndicator B x = affineIndicator (aff B) x := by
  classical
  unfold parityIndicator affineIndicator
  have key : (fun v => fieldBit (x v)) ∈ aff B ↔
      ∀ e ∈ B, (∑ v, e.coefficients v * fieldBit (x v)) ≠ e.rhs := by
    show (∀ e ∈ B, _ = _) ↔ _
    exact forall₂_congr (fun e _ => (zmod2_ne _ _).symm)
  by_cases h : ∀ e ∈ B, (∑ v, e.coefficients v * fieldBit (x v)) ≠ e.rhs
  · rw [if_pos h, if_pos (key.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.1 h'))]

/-! ### The lift -/

theorem lift_noTaut {m N : ℕ} (F : LiftSAParity.CNF (Fin N)) (g : (Fin m → Bool) → Bool) :
    SourceCNF (LiftSAParity.lift F g) := by
  intro D hD v ⟨h1, h2⟩
  unfold LiftSAParity.lift at hD
  obtain ⟨C, -, hC⟩ := Finset.mem_biUnion.1 hD
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hC
  unfold LiftSAParity.liftClause at h1 h2
  obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h1
  obtain ⟨u', -, hu'⟩ := Finset.mem_image.1 h2
  simp only [Prod.mk.injEq] at hu hu'
  rw [hu.1, hu'.1] at *
  have := hu.2.symm.trans hu'.2
  simp at this

theorem lift_mem {m N : ℕ} (F : LiftSAParity.CNF (Fin N)) (g : (Fin m → Bool) → Bool)
    (D : LiftSAParity.Clause (Fin N × Fin m)) (hD : D ∈ LiftSAParity.lift F g) :
    ∃ C ∈ F, ∃ ξ : Fin N × Fin m → Bool,
      LiftSAParity.Falsifies (blockMap g ξ) C ∧ D = LiftSAParity.liftClause C ξ := by
  unfold LiftSAParity.lift at hD
  obtain ⟨C, hCF, hC⟩ := Finset.mem_biUnion.1 hD
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hC
  exact ⟨C, hCF, α, fun l hl => (Finset.mem_filter.1 hα).2 l hl, rfl⟩

theorem theta_bounds {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (C : LiftSAParity.Clause (Fin N)) : 0 < clauseTheta g C ∧ clauseTheta g C ≤ 1 := by
  have hc : ∀ b, (1:ℝ) ≤ (gadgetFiber g b).card := fun b => by
    obtain ⟨x, hx⟩ := hg b
    have : 0 < (gadgetFiber g b).card := Finset.card_pos.2 ⟨x, by simp [gadgetFiber, hx]⟩
    exact_mod_cast this
  unfold clauseTheta
  constructor
  · exact Finset.prod_pos (fun i _ => inv_pos.2 (lt_of_lt_of_le one_pos (hc _)))
  · exact Finset.prod_le_one (fun i _ => (inv_pos.2 (lt_of_lt_of_le one_pos (hc _))).le)
      (fun i _ => inv_le_one_of_one_le₀ (hc _))

theorem errorBound_nonneg {m : ℕ} (g : (Fin m → Bool) → Bool) (R : ℕ) : 0 ≤ errorBound g R := by
  unfold errorBound; exact Real.rpow_nonneg (by norm_num) _

theorem spectralNorm_zero (N : ℕ) :
    FourierEntropyApprox.spectralNorm (fun _ : Fin N → Bool => (0 : ℝ)) = 0 := by
  simp [FourierEntropyApprox.spectralNorm, FourierEntropyApprox.fourierCoeff,
    FourierEntropyApprox.avg]

end AVC

theorem solution (m N w S R : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) (hstifling : LiftSAParity.IsOneStifling g)
    (hN : 1 ≤ N) (hS : 1 ≤ S) (F : LiftSAParity.CNF (Fin N))
    (hF : WidthAtMost F w) (hempty : ∀ C ∈ F, C.Nonempty)
    (hR : 1 ≤ R) (hRN : R ≤ N) (enc : EncodingCharge (Fin N × Fin m))
    (hcert : HasParityCertificate (LiftSAParity.lift F g) enc S) :
    ∃ (β : {C // C ∈ F} → NNReal) (J : ConicalRepresentation (Fin N))
      (E : (Fin N → Bool) → ℝ),
      (∀ z, (∑ C : {C // C ∈ F}, (β C : ℝ) * clauseIndicator C.val z) =
        1 + J.value z + E z) ∧
      (∑ C : {C // C ∈ F}, (β C : ℝ)) ≤ (S : ℝ) ∧
      (Finset.univ.filter (fun C => β C ≠ 0)).card ≤ S ∧
      J.DegreeLE R ∧ J.mass ≤ (normalizationBudget m N S : ℝ) * (2 : ℝ) ^ R ∧
      (∀ z, 0 ≤ J.value z ∧ J.value z ≤ (normalizationBudget m N S : ℝ)) ∧
      (∀ z, 0 ≤ E z) ∧
      FourierEntropyApprox.spectralNorm E ≤ (normalizationBudget m N S : ℝ) * errorBound g R ∧
      (w ≤ R → MultilinearDegreeLE E R) ∧ (R = N → E = 0) := by
  classical
  -- Step A: normalization on the lifted variables
  obtain ⟨q, hqV, hqA, hqM, hqS⟩ := Aux.normalization_general S (LiftSAParity.lift F g)
    (AVC.lift_noTaut F g) enc hcert
  set T : ℝ := (normalizationBudget m N S : ℝ) with hTdef
  set P := q.nonnegativePart with hPdef
  set n := P.length with hn
  set b : Fin n → ℝ := fun i => ((P[i.1]).weight : ℝ) with hbdef
  set A : Fin n → AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2) :=
    fun i => AVC.aff (P[i.1]).clause with hAdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => Nat.cast_nonneg _
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hbsum : ∑ i, b i ≤ T := by
    have h1 : ∑ i : Fin n, (P[i.1]).weight = (P.map (fun t => t.weight)).sum :=
      Fin.sum_univ_fun_getElem P (fun t => t.weight)
    have h2 : (P.map (fun t => t.weight)).sum ≤ (m * N + 2) * S := by
      have := hqM
      unfold NormalizedCertificate.mass at this
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      have e : (N * m + 2) * S = (m * N + 2) * S := by ring
      rw [← hPdef] at this
      omega
    have h3 : ∑ i : Fin n, (P[i.1]).weight ≤ normalizationBudget m N S := by
      rw [h1]; exact h2
    show ∑ i : Fin n, ((P[i.1]).weight : ℝ) ≤ (normalizationBudget m N S : ℝ)
    exact_mod_cast h3
  -- Step B: pointwise identity on the lifted cube, rewritten with affine indicators
  have hX : ∀ X : Fin N × Fin m → Bool,
      (∑ D : {D // D ∈ LiftSAParity.lift F g}, (q.axiomCoefficient D : ℝ) *
        clauseIndicator D.val X) = 1 + ∑ i, b i * affineIndicator (A i) X := by
    intro X
    rw [hqV X]
    congr 1
    rw [← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hbdef, hAdef, AVC.parity_eq_aff]
    rfl
  -- averaging both sides
  have hconst := (averaging_properties m N g hg).2.2.2.1 1
  have havg : ∀ z : Fin N → Bool,
      (∑ D : {D // D ∈ LiftSAParity.lift F g}, (q.axiomCoefficient D : ℝ) *
        average g (clauseIndicator D.val) z) =
        1 + ∑ i, b i * average g (affineIndicator (A i)) z := by
    intro z
    have this : average g (fun X => ∑ D : {D // D ∈ LiftSAParity.lift F g},
        (q.axiomCoefficient D : ℝ) * clauseIndicator D.val X) z =
        average g (fun X => 1 + ∑ i, b i * affineIndicator (A i) X) z :=
      congrArg (fun f => average g f z) (funext hX)
    rw [AVC.avg_sum] at this
    rw [AVC.avg_add, AVC.avg_sum] at this
    simp only [AVC.avg_smul] at this
    rw [hconst] at this
    exact this
  -- Step C: choose source clauses for lifted clauses
  have hch : ∀ D : {D // D ∈ LiftSAParity.lift F g}, ∃ C : {C // C ∈ F},
      ∃ ξ : Fin N × Fin m → Bool, LiftSAParity.Falsifies (blockMap g ξ) C.val ∧
        D.val = LiftSAParity.liftClause C.val ξ := fun D => by
    obtain ⟨C, hC, ξ, h1, h2⟩ := AVC.lift_mem F g D.val D.2
    exact ⟨⟨C, hC⟩, ξ, h1, h2⟩
  choose CD ξD hfals hDeq using hch
  have hθ : ∀ D : {D // D ∈ LiftSAParity.lift F g},
      average g (clauseIndicator D.val) =
        fun z => clauseTheta g (CD D).val * clauseIndicator (CD D).val z := by
    intro D
    rw [hDeq D]
    exact (lifted_clause_image m N g hg hstifling (CD D).val (hF.2.1 _ (CD D).2) (ξD D)
      (hfals D)).2.2
  set a : {D // D ∈ LiftSAParity.lift F g} → ℝ := fun D => (q.axiomCoefficient D : ℝ) with hadef
  have ha0 : ∀ D, 0 ≤ a D := fun D => Nat.cast_nonneg _
  set βr : {C // C ∈ F} → ℝ := fun C =>
    (∑ D ∈ Finset.univ.filter (fun D => CD D = C), a D) * clauseTheta g C.val with hβrdef
  have hβr0 : ∀ C, 0 ≤ βr C := fun C =>
    mul_nonneg (Finset.sum_nonneg (fun D _ => ha0 D)) (AVC.theta_bounds g hg C.val).1.le
  set β : {C // C ∈ F} → NNReal := fun C => (βr C).toNNReal with hβdef
  have hβ : ∀ C, (β C : ℝ) = βr C := fun C => Real.coe_toNNReal _ (hβr0 C)
  -- the averaged identity
  have hid : ∀ z : Fin N → Bool, (∑ C : {C // C ∈ F}, (β C : ℝ) * clauseIndicator C.val z) =
      1 + ∑ i, b i * average g (affineIndicator (A i)) z := by
    intro z
    rw [← havg z]
    simp only [hβ, hβrdef]
    have e1 : ∀ D : {D // D ∈ LiftSAParity.lift F g},
        (q.axiomCoefficient D : ℝ) * average g (clauseIndicator D.val) z =
          a D * (clauseTheta g (CD D).val * clauseIndicator (CD D).val z) := by
      intro D; rw [hθ D]
    rw [Finset.sum_congr rfl (fun D _ => e1 D)]
    rw [← Finset.sum_fiberwise (s := Finset.univ) CD]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun D hD => ?_)
    rw [(Finset.mem_filter.1 hD).2]; ring
  -- mass of β
  have haxsum : ∑ D, a D ≤ (S : ℝ) := by
    have : q.axiomMass = ∑ D, q.axiomCoefficient D := rfl
    simp only [hadef]
    exact_mod_cast (this ▸ hqA)
  have hβsum : (∑ C : {C // C ∈ F}, (β C : ℝ)) ≤ (S : ℝ) := by
    simp only [hβ]
    calc ∑ C, βr C ≤ ∑ C : {C // C ∈ F}, ∑ D ∈ Finset.univ.filter (fun D => CD D = C), a D := by
          refine Finset.sum_le_sum (fun C _ => ?_)
          exact mul_le_of_le_one_right (Finset.sum_nonneg (fun D _ => ha0 D))
            (AVC.theta_bounds g hg C.val).2
      _ = ∑ D, a D := Finset.sum_fiberwise (s := Finset.univ) CD a
      _ ≤ S := haxsum
  -- support of β
  have hβsupp : (Finset.univ.filter (fun C => β C ≠ 0)).card ≤ S := by
    have hsub : Finset.univ.filter (fun C => β C ≠ 0) ⊆
        (Finset.univ.filter (fun D => q.axiomCoefficient D ≠ 0)).image CD := by
      intro C hC
      have hC' : β C ≠ 0 := (Finset.mem_filter.1 hC).2
      have hne : (∑ D ∈ Finset.univ.filter (fun D => CD D = C), a D) ≠ 0 := by
        intro h0; apply hC'
        have h1 : βr C = 0 := by
          show (∑ D ∈ Finset.univ.filter (fun D => CD D = C), a D) * clauseTheta g C.val = 0
          rw [h0, zero_mul]
        show (βr C).toNNReal = 0
        rw [h1]; simp
      obtain ⟨D, hD, hDne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine Finset.mem_image.2 ⟨D, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        (Finset.mem_filter.1 hD).2⟩
      intro h; apply hDne; simp [hadef, h]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ ≤ S := by
        unfold NormalizedCertificate.axiomSupport at hqS
        convert hqS
  -- Step D: affine-to-conical for every parity summand
  have hatc := fun i : Fin n => affine_to_conical m N R g hg hstifling hN hR (A i)
  choose Ji Ei hJdeg hJmass hdec hpt hspec hEpt using hatc
  have havg01 : ∀ i z, 0 ≤ average g (affineIndicator (A i)) z ∧
      average g (affineIndicator (A i)) z ≤ 1 := fun i z =>
    ⟨le_trans (hpt i z).1 (hpt i z).2.1, (hpt i z).2.2⟩
  have hbavg : ∀ z, ∑ i, b i * average g (affineIndicator (A i)) z ≤ T := by
    intro z
    calc _ ≤ ∑ i, b i * 1 := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (havg01 i z).2 (hb0 i))
      _ ≤ T := by simpa using hbsum
  rcases eq_or_lt_of_le hRN with hRN' | hRN'
  · -- R = N : exact truth-table junta, no error
    set f : (Fin N → Bool) → ℝ := fun z => ∑ i, b i * average g (affineIndicator (A i)) z with hfdef
    have hf0 : ∀ z, 0 ≤ f z := fun z =>
      Finset.sum_nonneg (fun i _ => mul_nonneg (hb0 i) (havg01 i z).1)
    obtain ⟨J, hJd, hJv, hJm⟩ := Aux.junta_representation (Finset.univ : Finset (Fin N)) f hf0
      (fun x y h => by
        have : x = y := funext fun v => h v (Finset.mem_univ v)
        rw [this])
    refine ⟨β, J, fun _ => 0, ?_, hβsum, hβsupp, ?_, ?_, ?_, fun _ => le_refl _, ?_, ?_,
      fun _ => rfl⟩
    · intro z; rw [hid z, hJv z]; simp [hfdef]
    · simpa [Finset.card_univ, Fintype.card_fin, hRN'] using hJd
    · have hm : J.mass = ∑ x, f x := by
        simp only [Finset.card_univ, Fintype.card_fin] at hJm
        have h2 : (0:ℝ) < 2 ^ N := by positivity
        have := hJm
        rw [mul_comm] at this
        exact mul_left_cancel₀ h2.ne' this
      rw [hm, hRN']
      calc ∑ x, f x ≤ ∑ _x : Fin N → Bool, T := Finset.sum_le_sum (fun x _ => hbavg x)
        _ = T * 2 ^ N := by
          simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin, mul_comm]
    · intro z; rw [hJv z]; exact ⟨hf0 z, hbavg z⟩
    · rw [AVC.spectralNorm_zero]; exact mul_nonneg hT0 (AVC.errorBound_nonneg g R)
    · intro _
      exact ⟨0, AVC.ml_zero, by simp, fun x => by simp⟩
  · -- R < N : combine the decompositions
    obtain ⟨J, hJv, hJm, hJd, hJp⟩ := Aux.conical_combination (Finset.univ : Finset (Fin n))
      (fun i => ((P[i.1].weight : ℕ) : NNReal)) Ji
    have hc : ∀ i, (((P[i.1].weight : ℕ) : NNReal) : ℝ) = b i := fun i => by simp [hbdef]
    set E : (Fin N → Bool) → ℝ := fun z => ∑ i, b i * Ei i z with hEdef
    have hJv' : ∀ z, J.value z = ∑ i, b i * (Ji i).value z := fun z => by
      rw [hJv z]; simp only [hc]
    have hidJ : ∀ z, (∑ C : {C // C ∈ F}, (β C : ℝ) * clauseIndicator C.val z) =
        1 + J.value z + E z := by
      intro z
      rw [hid z, hJv' z, add_assoc]
      congr 1
      simp only [hEdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hdec i z]; ring
    refine ⟨β, J, E, hidJ, hβsum, hβsupp, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h hRN'.ne⟩
    · exact hJd R (fun i _ _ => hJdeg i)
    · rw [hJm]
      simp only [hc]
      calc ∑ i, b i * (Ji i).mass ≤ ∑ i, b i * (2:ℝ) ^ R :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hJmass i) (hb0 i))
        _ = (∑ i, b i) * 2 ^ R := by rw [Finset.sum_mul]
        _ ≤ T * 2 ^ R := mul_le_mul_of_nonneg_right hbsum (by positivity)
    · intro z
      rw [hJv' z]
      refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hb0 i) (hpt i z).1), ?_⟩
      calc _ ≤ ∑ i, b i * average g (affineIndicator (A i)) z := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hpt i z).2.1 (hb0 i))
        _ ≤ T := hbavg z
    · intro z
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hb0 i) (hEpt i z).1)
    · calc FourierEntropyApprox.spectralNorm E ≤ ∑ i, |b i| * FourierEntropyApprox.spectralNorm (Ei i) :=
            Aux.spectralNorm_combination_le Finset.univ b Ei
        _ ≤ ∑ i, b i * errorBound g R := Finset.sum_le_sum (fun i _ => by
            rw [abs_of_nonneg (hb0 i)]
            exact mul_le_mul_of_nonneg_left (hspec i) (hb0 i))
        _ = (∑ i, b i) * errorBound g R := by rw [Finset.sum_mul]
        _ ≤ T * errorBound g R := mul_le_mul_of_nonneg_right hbsum (AVC.errorBound_nonneg g R)
    · intro hwR
      refine ⟨(∑ C : {C // C ∈ F}, MvPolynomial.C (β C : ℝ) * clausePolynomial C.val) - 1 -
        J.polynomial, ?_, ?_, ?_⟩
      · refine AVC.ml_sub (AVC.ml_sub (AVC.ml_sum _ _ (fun C _ => AVC.ml_Cmul _ ?_)) AVC.ml_one)
          (Aux.conical_polynomial_basics J).1
        exact (Aux.clause_polynomial_basics C.val).1 (hF.2.1 _ C.2)
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans
          (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)) ?_)
        · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le (fun C _ => ?_))
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact le_trans (Aux.clause_polynomial_basics C.val).2.1 (le_trans (hF.2.2 _ C.2) hwR)
        · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _
        · exact (Aux.conical_polynomial_basics J).2.1 R (hJd R (fun i _ _ => hJdeg i))
      · intro x
        have hx := hidJ x
        simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_C, map_one]
        rw [(Aux.conical_polynomial_basics J).2.2 x |>.1]
        simp only [(Aux.clause_polynomial_basics _).2.2]
        linarith
