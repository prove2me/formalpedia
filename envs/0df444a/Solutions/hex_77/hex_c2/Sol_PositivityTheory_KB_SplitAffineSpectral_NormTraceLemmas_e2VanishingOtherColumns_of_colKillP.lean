-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.e2VanishingOtherColumns_of_colKillP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:21.991772+00:00
-- url     : https://prove2.me/submissions/d5b29914-beff-4cda-8042-9b2f24283c8a

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Theorems.hex_2b.hex_d0.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_pow_closed
import Theorems.hex_69.hex_e3.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_aeval_diff
import Theorems.hex_fc.hex_e4.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_add
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv
import Theorems.hex_5b.hex_03.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_zero
import Theorems.hex_7a.hex_20.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_dc
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PrismSpan
variable {P Q : Type} [Group P] [Group Q]
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution (hK : ColKillP) : E2VanishingOtherColumns := by
  intro P Q _ _ pr s hs u hu m hm p q hq x hx hdx hdh
  have hpz : ∀ (n : ℕ) (y : Fin n → Q), prism (fun v => v * u) (0 : (Fin (n + 1) → Q) → ℝ) y = 0 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [prism_succ]
      have : (fun w : Fin (n + 1) → Q => (0 : (Fin (n + 2) → Q) → ℝ) (Fin.cons (y 0) w)) = 0 := rfl
      rw [this, ih]
      simp
  have hlin : ∀ (n : ℕ) (k : ℕ) (c : Fin k → ℝ) (F : Fin k → (Fin (n + 1) → Q) → ℝ) (y : Fin n → Q),
      prism (fun v => v * u) (fun w => ∑ i, c i * F i w) y = ∑ i, c i * prism (fun v => v * u) (F i) y := by
    intro n
    induction n with
    | zero =>
      intro k c F y
      change (0 : ℝ) = ∑ i, c i * (0 : ℝ)
      simp
    | succ n ih =>
      intro k c F y
      rw [prism_succ]
      simp only [prism_succ]
      rw [ih k c (fun i w => F i (Fin.cons (y 0) w)) (Fin.tail y), ← Finset.sum_sub_distrib]
      congr 1
      funext i
      ring
  have htr : ∀ (n : ℕ) (G : (Fin (n + 1) → Q) → ℝ) (g : Q) (y : Fin n → Q),
      prism (fun v => v * u) G (fun j => g * y j) =
        prism (fun v => v * u) (fun v => G (fun j => g * v j)) y := by
    intro n
    induction n with
    | zero => intro G g y; rfl
    | succ n ih =>
      intro G g y
      rw [prism_succ, prism_succ]
      have e1 : (Fin.cons (g * y 0) (fun i => g * y i * u) : Fin (n + 2) → Q) =
          fun j => g * (Fin.cons (y 0) (fun i => y i * u) : Fin (n + 2) → Q) j := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [mul_assoc]
      have e2 : ∀ v : Fin (n + 1) → Q, (Fin.cons (g * y 0) (fun j => g * v j) : Fin (n + 2) → Q) =
          fun j => g * (Fin.cons (y 0) v : Fin (n + 2) → Q) j := by
        intro v
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
      have ih' := ih (fun w => G (Fin.cons (g * y 0) w)) g (Fin.tail y)
      simp only [e2] at ih'
      simp only [e1]
      congr 1
  let H : Bi P Q (p + 1) (q + 2) := fun x' y => prism (fun v => v * u) (fun x'' => x x'' y) x'
  have hA : dh H = Ru u x - x := by
    funext x' y
    have h := prism_dc (fun v => v * u) p (fun x'' => x x'' y) x'
    have h0 : dc (fun x'' => x x'' y) = 0 := by
      funext v
      exact congrFun (congrFun hdh v) y
    rw [h0, hpz, add_zero] at h
    exact h
  have hB : PInv pr H := by
    intro g x' y
    change prism (fun v => v * u) (fun x'' => x x'' (fun j => g * y j)) (fun i => pr g * x' i) =
      prism (fun v => v * u) (fun x'' => x x'' y) x'
    rw [htr]
    congr 1
    funext v
    exact hx g v y
  have hC : dv H = 0 := by
    funext x' y
    change dc (fun y' => prism (fun v => v * u) (fun x'' => x x'' y') x') y = 0
    simp only [dc]
    have := hlin (p + 1) (q + 3) (fun i => (-1) ^ (i : ℕ)) (fun i x'' => x x'' (fun j => y (i.succAbove j))) x'
    rw [← this]
    have h0 : (fun w => ∑ i : Fin (q + 3), (-1 : ℝ) ^ (i : ℕ) * x w (fun j => y (i.succAbove j))) = 0 := by
      funext w
      exact congrFun (congrFun hdx w) y
    rw [h0, hpz]
  have hdvadd : ∀ {a b : ℕ} (A B : Bi P Q a (b + 1)), dv (A + B) = dv A + dv B := by
    intro a b A B
    funext x y
    simp [dv, dc, Finset.sum_add_distrib, mul_add]
  have hdvsmul : ∀ {a b : ℕ} (c : ℝ) (A : Bi P Q a (b + 1)), dv (c • A) = c • dv A := by
    intro a b c A
    funext x y
    simp [dv, dc, Finset.mul_sum, mul_left_comm]
  have hdhadd : ∀ {a b : ℕ} (A B : Bi P Q (a + 1) b), dh (A + B) = dh A + dh B := by
    intro a b A B
    funext x y
    simp [dh, dc, Finset.sum_add_distrib, mul_add]
  have hdhsmul : ∀ {a b : ℕ} (c : ℝ) (A : Bi P Q (a + 1) b), dh (c • A) = c • dh A := by
    intro a b c A
    funext x y
    simp [dh, dc, Finset.mul_sum, mul_left_comm]
  have hD : ∀ g : Polynomial ℝ, PInv pr (Polynomial.aeval (RuL (P := P) u (p + 1) (q + 2)) g H) ∧
      dv (Polynomial.aeval (RuL (P := P) u (p + 1) (q + 2)) g H) = 0 := by
    intro g
    induction g using Polynomial.induction_on' with
    | add r t hr ht =>
      refine ⟨?_, ?_⟩
      · intro g' x' y
        rw [map_add, LinearMap.add_apply]
        simp only [Pi.add_apply]
        rw [hr.1 g' x' y, ht.1 g' x' y]
      · rw [map_add, LinearMap.add_apply, hdvadd, hr.2, ht.2, add_zero]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      obtain ⟨h1, h2⟩ := pow_closed pr s hs u hu hB hC n
      refine ⟨?_, ?_⟩
      · intro g' x' y
        simp only [Pi.smul_apply]
        rw [h1 g' x' y]
      · rw [hdvsmul, h2, smul_zero]
  have hE : ∀ (g : Polynomial ℝ) (F : Bi P Q (p + 1) (q + 2)),
      Polynomial.aeval (RuL (P := P) u (p + 2) (q + 2)) g (dh F) =
        dh (Polynomial.aeval (RuL (P := P) u (p + 1) (q + 2)) g F) := by
    intro g F
    induction g using Polynomial.induction_on' with
    | add r t hr ht =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hr, ht, hdhadd]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
        Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply, hdhsmul]
      congr 1
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
  obtain ⟨f, hf1, hf⟩ := hm q hq
  obtain ⟨E1, hE1, e1⟩ := hK P Q pr s hs u hu q f hf (a := p + 1) x hx hdx
  obtain ⟨E2, hE2, e2⟩ := aeval_diff pr s hs u hu hx hdx f
  have e1' : Polynomial.aeval (TcL (s u) (p + 2) (q + 2)) f x = dv E1 := e1
  have hfx : Polynomial.aeval (RuL (P := P) u (p + 2) (q + 2)) f x = dv E2 + dv E1 := by
    rw [← e1', ← e2, sub_add_cancel]
  set c := f.eval 1 with hc
  have hroot : (f - Polynomial.C c).IsRoot 1 := by simp [Polynomial.IsRoot, hc]
  have hdiv := (Polynomial.mul_divByMonic_eq_iff_isRoot (a := (1 : ℝ))).mpr hroot
  rw [mul_comm] at hdiv
  set g := (f - Polynomial.C c) /ₘ (Polynomial.X - Polynomial.C 1)
  have hkey : Polynomial.aeval (RuL (P := P) u (p + 2) (q + 2)) f x - c • x =
      dh (Polynomial.aeval (RuL (P := P) u (p + 1) (q + 2)) g H) := by
    have h := congrArg (fun r => Polynomial.aeval (RuL (P := P) u (p + 2) (q + 2)) r x) hdiv
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Module.End.mul_apply,
      LinearMap.sub_apply, Module.algebraMap_end_apply, map_one, Module.End.one_apply, one_smul] at h
    rw [← h, ← hE, hA, map_sub]
    rfl
  obtain ⟨hG1, hG2⟩ := hD g
  refine ⟨-(c⁻¹) • Polynomial.aeval (RuL (P := P) u (p + 1) (q + 2)) g H, c⁻¹ • (E2 + E1), ?_, ?_, ?_, ?_⟩
  · intro g' x' y
    simp only [Pi.smul_apply]
    rw [hG1 g' x' y]
  · rw [hdvsmul, hG2, smul_zero]
  · intro g' x' y
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hE1 g' x' y, hE2 g' x' y]
  · rw [hdhsmul, hdvsmul, hdvadd, ← hkey, ← hfx]
    rw [neg_smul, smul_sub, smul_smul, inv_mul_cancel₀ hf1, one_smul]
    abel
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
