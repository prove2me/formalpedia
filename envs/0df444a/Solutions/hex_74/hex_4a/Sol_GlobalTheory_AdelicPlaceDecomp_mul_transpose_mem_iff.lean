-- Prove2me | solution 1 for GlobalTheory.AdelicPlaceDecomp.mul_transpose_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:55.663784+00:00
-- url     : https://prove2.me/submissions/75c29325-11be-47c4-99ac-fb642ea7779b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
import Theorems.hex_c1.hex_0b.Thm_GlobalTheory_AdelicPlaceDecomp_idemAt_smul_of_mem_latAtV
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_AdelicPlaceDecomp_mul_transpose_eq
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
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaceDecomp
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicPlaceDecomp
theorem _root_.solution {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (w : Pl F) {s : AF F}
    (hs : s * idemAt w = idemAt w) {K Ki H Hi : Matrix (Fin d) (Fin d) (AE F E)} (hK : K - 1 = s • (H - 1))
    (hKi : Ki - 1 = s • (Hi - 1)) (hKK : Ki * K = 1) (s1 : ∀ γ ∈ latAtV X Y w, γ * Hᵀ ∈ latAtV X Y w)
    (s2 : ∀ γ ∈ latAtV X Y w, γ * Hiᵀ ∈ latAtV X Y w) (γ : Matrix (Fin n) (Fin d) (AE F E)) :
    γ * Kᵀ ∈ latAtV X Y w ↔ γ ∈ latAtV X Y w := by
  constructor
  · intro hγ
    have h := s2 _ hγ
    rwa [← mul_transpose_eq hs (idemAt_smul_of_mem_latAtV X Y w _ hγ) hKi, Matrix.mul_assoc, ← transpose_mul, hKK,
      transpose_one, Matrix.mul_one] at h
  · intro hγ
    rw [mul_transpose_eq hs (idemAt_smul_of_mem_latAtV X Y w _ hγ) hK]
    exact s1 _ hγ
end GlobalTheory.AdelicPlaceDecomp
