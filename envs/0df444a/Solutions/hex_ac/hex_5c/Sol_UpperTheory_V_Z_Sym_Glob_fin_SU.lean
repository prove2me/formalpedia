-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.fin_SU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:30:33.296081+00:00
-- url     : https://prove2.me/submissions/69569a67-79d8-4d29-9f68-301d7dbe871a

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Theorems.hex_5d.hex_46.Thm_UpperTheory_V_Z_Sym_Glob_coords_glob
import Theorems.hex_d2.hex_d1.Thm_UpperTheory_V_Z_Sym_Glob_ne_zero_of_neg
import Theorems.hex_da.hex_27.Thm_UpperTheory_V_Z_Sym_Glob_det_Dm
import Theorems.hex_05.hex_0f.Thm_UpperTheory_V_Z_Sym_Glob_exists_nat_mul
import Theorems.hex_4a.hex_b5.Thm_UpperTheory_V_Z_Sym_Glob_mt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
private theorem fin_box [IsTotallyReal F] (c : F) (hc : c ≠ 0) (A : F) :
    {x : F | IsIntegral ℤ (c * x) ∧ ∀ σ : F →+* ℝ, σ x ^ 2 ≤ σ A}.Finite := by
  have h := Embeddings.finite_of_norm_le F ℂ (∑ φ : F →+* ℂ, ‖φ c‖ * (‖φ A‖ + 1))
  refine (h.preimage (f := fun x : F => c * x) (mul_right_injective₀ hc).injOn).subset ?_
  rintro x ⟨hx, hA⟩
  refine ⟨hx, fun φ => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun φ : F →+* ℂ => ‖φ c‖ * (‖φ A‖ + 1)) (fun _ _ => by positivity)
    (Finset.mem_univ φ))
  have hr : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  have e : ∀ y, ‖φ y‖ = |hr.embedding y| := fun y => by
    rw [← hr.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hA hr.embedding
  simp only [map_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [e, e]
  nlinarith [le_abs_self (hr.embedding A), sq_abs (hr.embedding x), abs_nonneg (hr.embedding x),
    sq_nonneg (|hr.embedding x| - 1)]
variable {Δ : F}
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (n : ℕ) (hn : n ≠ 0) :
    {γ : SU Δ | ∀ (v : Pl F) i j, IsIntegral (Ov v) ((n : Lsq (Kv v) (cv v Δ)) * lmap (cv v) Δ (mt (γ : DX Δ) i j))}.Finite := by
  obtain ⟨m, hm0, hm⟩ := exists_nat_mul Δ
  have hΔ := ne_zero_of_neg hneg
  have hc : (2 * m * Δ * n : F) ≠ 0 := by simp [hΔ, hm0, hn]
  have h1 := fin_box _ hc 1
  have h2 := fin_box _ hc (-Δ⁻¹)
  refine (((h1.prod h2).prod (h1.prod h2)).preimage (f := fun γ : SU Δ =>
    (((mt (γ : DX Δ) 0 0).re, (mt (γ : DX Δ) 0 0).im), ((mt (γ : DX Δ) 0 1).re, (mt (γ : DX Δ) 0 1).im))) ?_).subset ?_
  · intro γ _ γ' _ h
    simp only [Prod.mk.injEq] at h
    have e0 : mt (γ : DX Δ) 0 0 = mt (γ' : DX Δ) 0 0 := QuadraticAlgebra.ext h.1.1 h.1.2
    have e1 : mt (γ : DX Δ) 0 1 = mt (γ' : DX Δ) 0 1 := QuadraticAlgebra.ext h.2.1 h.2.2
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    change mt (γ : DX Δ) = mt (γ' : DX Δ)
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact e0
    · exact e1
    · exact (mt_mem _).2.trans (e1 ▸ (mt_mem _).2.symm)
    · exact (mt_mem _).1.trans (e0 ▸ (mt_mem _).1.symm)
  · intro γ hγ
    have hi := fun i j => coords_glob (a := (n : Lsq F Δ) * mt (γ : DX Δ) i j) (fun v => by
      rw [map_mul, map_natCast]; exact hγ v i j) hm
    have hd : (mt (γ : DX Δ)).det = 1 := congrArg Units.val γ.2
    rw [det_Dm (mt_mem _)] at hd
    have hd' := congrArg QuadraticAlgebra.re hd
    rw [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_one] at hd'
    have hs := fun σ : F →+* ℝ => congrArg σ hd'
    simp only [map_sub, map_add, map_mul, map_pow, map_one] at hs
    have key : ∀ (σ : F →+* ℝ) (x : ℝ), -σ Δ * x ^ 2 ≤ 1 → x ^ 2 ≤ σ (-Δ⁻¹) := fun σ x h => by
      rw [map_neg, map_inv₀, ← inv_neg, inv_eq_one_div, le_div_iff₀ (neg_pos.2 (hneg σ))]
      linarith
    have pos : ∀ (σ : F →+* ℝ) (x : ℝ), σ Δ * x ^ 2 ≤ 0 := fun σ x => mul_nonpos_of_nonpos_of_nonneg (hneg σ).le (sq_nonneg _)
    refine ⟨⟨⟨by simpa [mul_assoc] using (hi 0 0).1, fun σ => ?_⟩, by simpa [mul_assoc] using (hi 0 0).2, fun σ => key σ _ ?_⟩,
      ⟨by simpa [mul_assoc] using (hi 0 1).1, fun σ => ?_⟩, by simpa [mul_assoc] using (hi 0 1).2, fun σ => key σ _ ?_⟩
    all_goals
      have := hs σ
      have := pos σ (σ (mt (γ : DX Δ) 0 0).im)
      have := pos σ (σ (mt (γ : DX Δ) 0 1).im)
      have := sq_nonneg (σ (mt (γ : DX Δ) 0 0).re)
      have := sq_nonneg (σ (mt (γ : DX Δ) 0 1).re)
      simp only [map_one]
      linarith
end UpperTheory.V.Z.Sym.Glob
