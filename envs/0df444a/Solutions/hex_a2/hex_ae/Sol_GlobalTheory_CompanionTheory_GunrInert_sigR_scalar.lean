-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrInert.sigR_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:31.632776+00:00
-- url     : https://prove2.me/submissions/4616622e-e7f8-4eba-9811-4e3a2c1fca48

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_8d.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_GunrInert_sigR_tmul__bdcb183371d3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.GunrInert
theorem _root_.solution (σ : E →ₐ[F] E) {v : HeightOneSpectrum (𝓞 F)} (c : Fv F v) :
    sigR (Fv F v) σ (algebraMap (Fv F v) (Fv F v ⊗[F] E) c) = algebraMap (Fv F v) (Fv F v ⊗[F] E) c := by
  show sigR (Fv F v) σ (c ⊗ₜ[F] (1 : E)) = c ⊗ₜ[F] (1 : E)
  rw [sigR_tmul', map_one]
end GlobalTheory.CompanionTheory.GunrInert
