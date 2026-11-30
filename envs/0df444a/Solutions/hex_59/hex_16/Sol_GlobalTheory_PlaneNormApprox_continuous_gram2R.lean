-- Prove2me | solution 1 for GlobalTheory.PlaneNormApprox.continuous_gram2R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:54:02.600424+00:00
-- url     : https://prove2.me/submissions/9b18a46f-a8ce-40e5-ac4a-c47c1a58d630

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
import Theorems.hex_34.hex_57.Thm_GlobalTheory_PlaneNormApprox_continuous_hR
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F] [NumberField E] (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable [IsModuleTopology K (K ⊗[F] E)] [IsTopologicalRing (K ⊗[F] E)]
namespace GlobalTheory.PlaneNormApprox
theorem _root_.solution {X : Type} [TopologicalSpace X] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {f g : X → Fin M → K ⊗[F] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => gram2R K σ J (f t) (g t) := by
  unfold gram2R
  exact ((continuous_hR K σ J hf hf).mul (continuous_hR K σ J hg hg)).sub
    ((continuous_hR K σ J hf hg).mul (continuous_hR K σ J hg hf))
end GlobalTheory.PlaneNormApprox
