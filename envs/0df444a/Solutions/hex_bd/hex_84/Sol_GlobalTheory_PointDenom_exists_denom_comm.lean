-- Prove2me | solution 1 for GlobalTheory.PointDenom.exists_denom_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:38:49.898515+00:00
-- url     : https://prove2.me/submissions/ad7d25c5-3bda-4a9c-97f8-fac8eb6a7c8f

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinitePartDenominatorLeHeightPow
import Theorems.hex_41.hex_40.Thm_GlobalTheory_PointDenom_tmul_mem
import Theorems.hex_6d.hex_a1.Thm_GlobalTheory_PointDenom_natCast_mul_tmul
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_PointDenom_comm_eq_sum
import Theorems.hex_5d.hex_79.Thm_GlobalTheory_HolDict_ShortVec_exists_common_denom
import Theorems.hex_ca.hex_0f.Thm_GlobalTheory_SmoothForms_denom_exists_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PointDenom
open GlobalTheory.HolDict.ShortVec (intRing)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.PointDenom
theorem _root_.solution {m : ℕ} (b : Module.Basis (Fin m) F E) : ∃ c : ℕ, 0 < c ∧ ∀ (e : ℕ) (z : 𝔸 ⊗[F] E),
      (∀ k, (e : 𝔸) * (Algebra.TensorProduct.basis 𝔸 b).repr z k ∈ intRing F) →
      ((c * e : ℕ) : E ⊗[F] 𝔸) * Algebra.TensorProduct.comm F 𝔸 E z ∈ Formalism.L2.Herm.intAf F E := by
  obtain ⟨c, hc, h⟩ := GlobalTheory.HolDict.ShortVec.exists_common_denom (integralClosure ℤ E).toSubring b fun k => by
    obtain ⟨k, hk, r, hr⟩ := GlobalTheory.SmoothForms.denom_exists_int (b k)
    exact ⟨k, hk, hr ▸ r.2⟩
  refine ⟨c, hc, fun e z hz => ?_⟩
  rw [comm_eq_sum b, Finset.mul_sum]
  refine Subring.sum_mem _ fun k _ => ?_
  rw [natCast_mul_tmul]
  exact tmul_mem (h k) (hz k)
end GlobalTheory.PointDenom
