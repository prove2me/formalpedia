-- Prove2me | solution 1 for GlobalTheory.HaarSectionProd.coef_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:45:43.249273+00:00
-- url     : https://prove2.me/submissions/02a94150-182f-4f9b-854b-3e11f1ff25c3

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSectionStatement
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_7b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProduct
import Theorems.hex_a8.hex_da.Thm_GlobalTheory_HaarSectionProd_mul_inv_mem_frameFixer_of_agree_on_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.HaarSectionProd
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable (P : Frame E n r)
variable {P}
namespace GlobalTheory.HaarSectionProd
theorem _root_.solution {g k : HA R σ J} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) (R ⊗[F] E)}
    (hg : Coef P g A) (hk : Coef P k A) (hkS : k ∈ Ssub R σ J P) : g * k⁻¹ ∈ S0 R σ J P :=
  mul_inv_mem_frameFixer_of_agree_on_frame hkS fun b => by rw [hg b, hk b]
end GlobalTheory.HaarSectionProd
