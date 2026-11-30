-- Prove2me | solution 1 for GlobalTheory.Doubling.HgtDenom.std_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:17.174135+00:00
-- url     : https://prove2.me/submissions/291d11e5-7618-49b5-8399-1333efb490f5

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
import Theorems.hex_4a.hex_07.Thm_GlobalTheory_Doubling_HgtDenom_det_adjugate_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_20.hex_81.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_absFin_le_one
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Doubling.HgtDenom
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (M : GL (Fin n) (Fv F v ⊗[F] E)) (hM : ∀ i j, M.1 i j ∈ intLoc F E v) :
    ‖Algebra.norm (Fv F v) M.1.det‖₊ ≤ 1 ∧ ∀ m : ℕ, ‖(m : Fv F v)‖₊ ≤ ‖Algebra.norm (Fv F v) M.1.det‖₊ →
      ∀ y : Fin n → Fv F v ⊗[F] E, (∀ i, y i ∈ intLoc F E v) → ∀ i, (m • ((M⁻¹).1 *ᵥ y)) i ∈ intLoc F E v := by
  obtain ⟨hd, ha⟩ := det_adjugate_mem _ M.1 hM
  have hN := algebraMap_norm_eq hσ (R := Fv F v) M.1.det
  have hs := sigR_mem_intLoc σ hd
  have hint : ∀ a : Fv F v, algebraMap (Fv F v) (Fv F v ⊗[F] E) a ∈ intLoc F E v ↔ ‖a‖₊ ≤ 1 := fun a => by
    rw [mem_intLoc_iff_absFin_le_one, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, absFin_tmul_one]
  have hu : IsUnit M.1.det := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have h0 : Algebra.norm (Fv F v) M.1.det ≠ 0 := (hu.map (Algebra.norm (Fv F v))).ne_zero
  refine ⟨(hint _).1 (hN ▸ mul_mem hd hs), fun m hm y hy i => ?_⟩
  set c := Algebra.norm (Fv F v) M.1.det
  have ht : algebraMap (Fv F v) (Fv F v ⊗[F] E) (m / c) ∈ intLoc F E v :=
    (hint _).2 (by rw [nnnorm_div]; exact div_le_one_of_le₀ hm zero_le)
  have e1 : M.1.adjugate = M.1.det • (M⁻¹).1 := by
    calc M.1.adjugate = M.1.adjugate * (M.1 * (M⁻¹).1) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have e2 : (m : Fv F v ⊗[F] E) =
      algebraMap (Fv F v) (Fv F v ⊗[F] E) (m / c) * sigR (Fv F v) σ M.1.det * M.1.det := by
    rw [mul_assoc, mul_comm _ M.1.det, ← hN, ← map_mul, div_mul_cancel₀ _ h0, map_natCast]
  have e3 : (m • ((M⁻¹).1 *ᵥ y)) i =
      algebraMap (Fv F v) (Fv F v ⊗[F] E) (m / c) * sigR (Fv F v) σ M.1.det * (M.1.adjugate *ᵥ y) i := by
    rw [e1, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, e2, mul_assoc]
  rw [e3]
  refine mul_mem (mul_mem ht hs) ?_
  change ∑ j, M.1.adjugate i j * y j ∈ intLoc F E v
  exact sum_mem fun j _ => mul_mem (ha i j) (hy j)
end GlobalTheory.Doubling.HgtDenom
