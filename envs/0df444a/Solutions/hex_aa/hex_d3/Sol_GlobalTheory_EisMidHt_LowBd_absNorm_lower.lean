-- Prove2me | solution 1 for GlobalTheory.EisMidHt.LowBd.absNorm_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:33.401755+00:00
-- url     : https://prove2.me/submissions/05f6f51c-4d68-495e-92b0-f9d91d84f792

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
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
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt GlobalTheory.EisMidHt.LowBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.EisMidHt.LowBd
theorem _root_.solution {L : Submodule (𝓞 E) (Fin n → E)} {d : 𝓞 E}
    (hd : ∀ l ∈ L, ∀ i, ∃ z : 𝓞 E, algebraMap (𝓞 E) E z = (d : E) * l i) (hd0 : d ≠ 0)
    {y : Fin n → E} {i : Fin n} (hi : y i ≠ 0) {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI0 : I ≠ 0)
    (hI : ∀ c : E, c ∈ I ↔ c • y ∈ L) :
    1 ≤ |((Algebra.norm ℚ (d : E) : ℚ) : ℝ)| * |((Algebra.norm ℚ (y i) : ℚ) : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by
  set J := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) ((d : E) * y i) * I with hJ
  have hle : J ≤ 1 := by
    rw [hJ, FractionalIdeal.mul_le]
    intro p hp q hq
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hp
    obtain ⟨z, hz⟩ := hd _ ((hI q).1 hq) i
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r * z, ?_⟩
    rw [map_mul, hz, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    ring
  have hd' : (d : E) ≠ 0 := by exact_mod_cast hd0
  have hJ0 : J ≠ 0 := mul_ne_zero (by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact mul_ne_zero hd' hi) hI0
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  have hJ₀0 : J₀ ≠ ⊥ := by
    rintro rfl; apply hJ0; rw [← hJ₀, FractionalIdeal.coeIdeal_bot]
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm J := by
    rw [← hJ₀, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hJ₀0)
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton, map_mul, abs_mul] at h1
  exact_mod_cast h1
end GlobalTheory.EisMidHt.LowBd
