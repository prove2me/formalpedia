-- Prove2me | solution 2 for GlobalTheory.T.exists_isotropic_indefinite_skewHermitian_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:54.029188+00:00
-- url     : https://prove2.me/submissions/8492ff8c-8f3f-4d9c-8bd8-9668c1a05291

import Mathlib
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSkewHermitianCm
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_b6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSkewHermitianCmStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7c.hex_42.Thm_GlobalTheory_PlaneSkew_exists_isotropic_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r s : ℕ), (∀ i j, σ (J j i) = -J i j) →
    (∀ w, HasSig (Complex.I • J.map (B.emb w).1) r s) → 1 ≤ r → 1 ≤ s → 3 ≤ n →
    ∃ x : Fin n → E, x ≠ 0 ∧ form σ J x x = 0 := by
  first | exact @GlobalTheory.PlaneSkew.exists_isotropic_skew | exact GlobalTheory.PlaneSkew.exists_isotropic_skew | (intros; apply GlobalTheory.PlaneSkew.exists_isotropic_skew <;> assumption)
end _root_.GlobalTheory.T
