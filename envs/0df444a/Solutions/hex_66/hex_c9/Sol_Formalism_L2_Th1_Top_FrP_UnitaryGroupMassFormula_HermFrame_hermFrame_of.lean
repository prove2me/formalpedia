-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.hermFrame_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:40:49.616341+00:00
-- url     : https://prove2.me/submissions/f9223c9a-27fe-46c6-a533-f4a6902d6168

import Definitions.hex_89.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_FrobStep
import Definitions.hex_eb.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Assembly
import Theorems.hex_a3.hex_82.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_bd4_mul_apply
import Theorems.hex_29.hex_f7.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_bd4_mul
import Theorems.hex_cf.hex_4d.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_bd4_map
import Theorems.hex_10.hex_33.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_blockShift_map
import Theorems.hex_c1.hex_4e.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_sq_sq
import Theorems.hex_79.hex_62.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_lmat_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution (hF : FrobStep) (hR : RatStep) (hL : LocCore) : Formalism.L2.Th1.Top.FrP.HermFrame := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcm l _ hl hldK hsq ι σ hσ n _ _ h Λ g₀ g₁ hlat hiso hidx
  obtain ⟨P₀, M₁, M₂, R₁, R₂, c, hc, hg, hRR, hU⟩ :=
    hR a₀ b₀ c₀ dK ha hdK lam hlam hcm l hl hldK hsq n h Λ g₀ g₁ hlat hiso hidx
  obtain ⟨hnorm, δ, hδ, hσδ⟩ := hF l dK hl hldK hcm.2.2.2 hcm.2.2.1 hsq ι σ hσ
  have hδ2 : δ ^ 2 = -(dK : MaximalUnramifiedExtension l) := by
    apply Subtype.ext
    have e1 : ((δ ^ 2 : MaximalUnramifiedExtension l) : ℂ_[l]) = (δ : ℂ_[l]) ^ 2 := rfl
    have e2 : ((-(dK : MaximalUnramifiedExtension l) : MaximalUnramifiedExtension l) : ℂ_[l]) = -(dK : ℂ_[l]) := by simp
    rw [e1, e2, hδ, ← map_pow, sq_sq, map_neg, map_natCast]
  have hmulι : ∀ {p q r : Type} [Fintype q] (A : Matrix p q ℂ) (B : Matrix q r ℂ),
      (A * B).map ι = A.map ι * B.map ι := by
    intro p q r _ A B
    have : (A * B).map (ι : ℂ →+* ℂ_[l]) = A.map (ι : ℂ →+* ℂ_[l]) * B.map (ι : ℂ →+* ℂ_[l]) :=
      Matrix.map_mul
    simpa using this
  have hinj : ∀ {p q : Type}, Function.Injective
      (fun A : Matrix p q (MaximalUnramifiedExtension l) => A.map (MaximalUnramifiedExtension l).subtype) :=
    fun {p q} => Matrix.map_injective Subtype.val_injective
  have hLeq : (lmat δ M₁ M₂).transpose * bd4 (lmat δ R₁ R₂) * lmat δ M₁ (-M₂) =
      (c : MaximalUnramifiedExtension l) • (1 : Matrix (Fin 4 × n) (Fin 4 × n) (MaximalUnramifiedExtension l)) := by
    apply hinj
    have h1 := congrArg (fun A => A.map ι) hRR
    simp only [hmulι, Matrix.transpose_map, bd4_map ι (map_zero ι)] at h1
    simp only [Matrix.map_mul, Matrix.transpose_map, bd4_map (MaximalUnramifiedExtension l).subtype (map_zero _),
      lmat_coe dK ι δ hδ]
    rw [h1]
    ext x y
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [map_ratCast]
  have hUk : ∀ k : Fin 4, ∃ U₁ U₂ : Matrix (Fin 4 × n) (Fin 4 × n) ℚ,
      (∀ x y, padicNorm l (U₁ x y) ≤ 1 ∧ padicNorm l (U₂ x y) ≤ 1) ∧
      bmv0 k * lmat δ M₁ M₂ = lmat δ M₁ M₂ * lmat δ U₁ U₂ := by
    intro k
    obtain ⟨U₁, U₂, hUn, hUe⟩ := hU k
    refine ⟨U₁, U₂, hUn, ?_⟩
    apply hinj
    have h1 := congrArg (fun A => A.map ι) hUe
    simp only [hmulι, blockShift_map ι (map_zero ι) (map_one ι)] at h1
    simp only [Matrix.map_mul, blockShift_map (MaximalUnramifiedExtension l).subtype (map_zero _) (map_one _),
      lmat_coe dK ι δ hδ]
    exact h1
  obtain ⟨T, Ti, hTTi, hUn⟩ := hL l dK σ δ hl hldK hsq hnorm hδ2 hσδ n M₁ M₂ R₁ R₂ c hc hLeq hUk
  refine ⟨bd4 Ti * lmat δ M₁ M₂, ι lam⁻¹ • (P₀.map ι * T.map (MaximalUnramifiedExtension l).subtype), hUn, ?_⟩
  intro i' i w
  have hγ : (bd4 Ti * lmat δ M₁ M₂).map (MaximalUnramifiedExtension l).subtype =
      bd4 (Ti.map (MaximalUnramifiedExtension l).subtype) * (kmat dK M₁ M₂).map ι := by
    rw [Matrix.map_mul, bd4_map (MaximalUnramifiedExtension l).subtype (map_zero _), lmat_coe dK ι δ hδ]
  have hTT : T.map (MaximalUnramifiedExtension l).subtype * Ti.map (MaximalUnramifiedExtension l).subtype = 1 := by
    rw [← Matrix.map_mul, hTTi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hB : bd4 (ι lam⁻¹ • (P₀.map ι * T.map (MaximalUnramifiedExtension l).subtype)) * bd4 (Ti.map (MaximalUnramifiedExtension l).subtype) =
      bd4 (ι lam⁻¹ • P₀.map ι) := by
    rw [bd4_mul, Matrix.smul_mul, Matrix.mul_assoc, hTT, Matrix.mul_one]
  have hsm : ∀ (x : ℂ_[l]) (Q : Matrix n n ℂ_[l]), bd4 (x • Q) = x • bd4 Q := by
    intro x Q
    ext p q
    simp only [bd4, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hG : (gmat g₁).map ι = bd4 (ι lam⁻¹ • P₀.map ι) * (kmat dK M₁ M₂).map ι := by
    rw [hg, hsm, Matrix.smul_mul, ← bd4_map ι (map_zero ι), ← hmulι]
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  calc ∑ j, (ι lam⁻¹ • (P₀.map ι * T.map (MaximalUnramifiedExtension l).subtype)) i j *
        (((bd4 Ti * lmat δ M₁ M₂) (i', j) w : MaximalUnramifiedExtension l) : ℂ_[l])
      = (bd4 (ι lam⁻¹ • (P₀.map ι * T.map (MaximalUnramifiedExtension l).subtype)) *
          (bd4 Ti * lmat δ M₁ M₂).map (MaximalUnramifiedExtension l).subtype) (i', i) w := by
        rw [bd4_mul_apply]
        rfl
    _ = (gmat g₁).map ι (i', i) w := by
        rw [hγ, ← Matrix.mul_assoc, hB, hG]
    _ = ι (g₁.symm (Pi.single w 1) (i', i)) := rfl
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
