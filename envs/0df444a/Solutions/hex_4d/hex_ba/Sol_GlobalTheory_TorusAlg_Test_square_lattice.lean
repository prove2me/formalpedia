-- Prove2me | solution 1 for GlobalTheory.TorusAlg.Test.square_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:45.895798+00:00
-- url     : https://prove2.me/submissions/ebdf083c-73bf-4d55-8922-9d20302bd321

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Theorems.hex_24.hex_71.Thm_GlobalTheory_TorusAlg_Test_section_ne_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
open GlobalTheory GlobalTheory.TorusAlg GlobalTheory.TorusAlg.Test
namespace GlobalTheory.TorusAlg.Test
theorem _root_.solution (H : TorusAlgebraic) :
    ∃ (P : Out.PolAV (Sp ℂ)) (th : P.L.Sec) (f : P.A ⟶ P.A), P.g = 1 ∧ IsMonHom f ∧ f ≠ 𝟙 _ ∧
      (∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, x ≠ 1 ∧ x * x = 1) ∧
      (∃ (i : P.L.ι) (x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A), valAt' x.left (P.L.U i) (th.f i) ≠ 0) ∧
      ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, (x ≫ f ≫ f) * x = 1 := by
  have hs : (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).IsSymm := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hp : ((!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).map Complex.im).PosDef := by
    convert (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) using 1
    ext i j; fin_cases i; fin_cases j; simp
  have ha : ∀ i : Fin 1, (fun _ => 1 / 2 : Fin 1 → ℂ) i = 0 ∨ (fun _ => 1 / 2 : Fin 1 → ℂ) i = 1 / 2 :=
    fun _ => Or.inr rfl
  obtain ⟨P, u, th, hg, hΛ, -, hth, -, -, hF⟩ := H 1 _ _ _ hs hp ha ha
  have mem : ∀ z : Fin 1 → ℂ, z ∈ u.Λ ↔ ∃ m n : ℤ, z 0 = m + Complex.I * n := by
    intro z
    rw [hΛ]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m 0, n 0, by simp [Matrix.mulVec, dotProduct]⟩
    · rintro ⟨m, n, h⟩
      refine ⟨fun _ => m, fun _ => n, funext fun i => ?_⟩
      fin_cases i
      simpa [Matrix.mulVec, dotProduct] using h
  obtain ⟨f, hf, hfz⟩ := hF (Complex.I • LinearMap.id) (by
    intro l hl
    obtain ⟨m, n, h⟩ := (mem l).1 hl
    refine (mem _).2 ⟨-n, m, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, h]
    push_cast
    linear_combination (n : ℂ) * Complex.I_mul_I)
  have h0 : u.ex 0 = 1 := (u.ker 0).2 u.Λ.zero_mem
  have half : ∀ m : ℤ, (m : ℝ) ≠ 1 / 2 := fun m h => by
    have : (2 * m : ℝ) = 1 := by linarith
    have : (2 * m : ℤ) = 1 := by exact_mod_cast this
    omega
  refine ⟨P, th, f, hg, hf, ?_, ⟨u.ex fun _ => 1 / 2, ?_, ?_⟩, ?_, ?_⟩
  · rintro rfl
    have h1 := hfz fun _ => 1 / 2
    rw [Category.comp_id] at h1
    have h2 : u.ex ((Complex.I • LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) (fun _ => 1 / 2) + fun _ => 1 / 2) = 1 := by
      rw [u.ex_add, h1, ← u.ex_add, u.ker, mem]
      exact ⟨1, 0, by simp; norm_num⟩
    rw [u.ker, mem] at h2
    obtain ⟨m, n, h⟩ := h2
    have := congrArg Complex.re h
    simp at this
    exact half m (by linarith)
  · intro h
    rw [u.ker, mem] at h
    obtain ⟨m, n, h⟩ := h
    have := congrArg Complex.re h
    simp at this
    exact half m (by linarith)
  · rw [← u.ex_add, u.ker, mem]
    exact ⟨1, 0, by simp; norm_num⟩
  · obtain ⟨i, z, h⟩ := section_ne_zero P.isLB u th hs hp ha ha hth
    exact ⟨i, _, h⟩
  · intro x
    obtain ⟨z, rfl⟩ := u.ex_onto x
    rw [← Category.assoc, ← hfz, ← hfz, ← u.ex_add, ← h0]
    congr 1
    simp [smul_smul]
end GlobalTheory.TorusAlg.Test
