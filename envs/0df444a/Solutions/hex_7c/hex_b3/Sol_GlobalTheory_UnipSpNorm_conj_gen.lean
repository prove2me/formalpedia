-- Prove2me | solution 1 for GlobalTheory.UnipSpNorm.conj_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:40.850681+00:00
-- url     : https://prove2.me/submissions/d2e4233c-ed66-4a9b-9f1f-c5894e4f784f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitUnipotent
import Theorems.hex_39.hex_1f.Thm_GlobalTheory_UnipSpNorm_mat_mul_inv
import Theorems.hex_4c.hex_8f.Thm_GlobalTheory_UnipSpNorm_perp_map
import Theorems.hex_2d.hex_ba.Thm_GlobalTheory_UnipSpNorm_perp_iff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.UnipSpNorm
open GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnipSpNorm
theorem _root_.solution {d j : ℕ} (W : Spc F E d) (Y : Matrix (Fin d) (Fin j) E) (g : UA σ W.J)
    (C C' : Matrix (Fin j) (Fin j) (AE F E)) (hC : mat g * incM F Y = incM F Y * C)
    (hC' : mat g⁻¹ * incM F Y = incM F Y * C') (u : UA σ W.J)
    (hu : u ∈ {u : UA σ W.J | mat u * incM F Y = incM F Y ∧
      (∀ z, (∀ k, formA σ W.J z (incV F fun i => Y i k) = 0) → ∃ a, mat u *ᵥ z = z + incM F Y *ᵥ a) ∧
      ∀ z k, formA σ W.J (mat u *ᵥ z - z) (incV F fun i => Y i k) = 0}) :
    g * u * g⁻¹ ∈ {u : UA σ W.J | mat u * incM F Y = incM F Y ∧
      (∀ z, (∀ k, formA σ W.J z (incV F fun i => Y i k) = 0) → ∃ a, mat u *ᵥ z = z + incM F Y *ᵥ a) ∧
      ∀ z k, formA σ W.J (mat u *ᵥ z - z) (incV F fun i => Y i k) = 0} := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hm : mat (g * u * g⁻¹) = mat g * mat u * mat g⁻¹ := rfl
  have hCi : mat g⁻¹⁻¹ * incM F Y = incM F Y * C := by rw [inv_inv]; exact hC
  have hback : ∀ z, mat g *ᵥ (mat g⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, mat_mul_inv, Matrix.one_mulVec]
  refine ⟨?_, fun z hz => ?_, fun z k => ?_⟩
  · rw [hm, Matrix.mul_assoc, hC', ← Matrix.mul_assoc, Matrix.mul_assoc (mat g), hu1, Matrix.mul_assoc, ← hC',
      ← Matrix.mul_assoc, mat_mul_inv, Matrix.one_mul]
  · have hw := perp_map (J := W.J) Y g⁻¹ C hCi z ((perp_iff W.J Y z).1 hz)
    obtain ⟨a, ha⟩ := hu2 _ ((perp_iff W.J Y _).2 hw)
    refine ⟨C *ᵥ a, ?_⟩
    rw [hm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_add, hback, Matrix.mulVec_mulVec, hC,
      ← Matrix.mulVec_mulVec]
  · have h3 : mat (g * u * g⁻¹) *ᵥ z - z = mat g *ᵥ (mat u *ᵥ (mat g⁻¹ *ᵥ z) - mat g⁻¹ *ᵥ z) := by
      rw [Matrix.mulVec_sub, hback, hm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h4 := (perp_iff W.J Y _).1 fun k => hu3 (mat g⁻¹ *ᵥ z) k
    rw [h3]
    exact (perp_iff W.J Y _).2 (perp_map (J := W.J) Y g C' hC' _ h4) k
end GlobalTheory.UnipSpNorm
