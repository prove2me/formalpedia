-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrInert.norm_scalar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:00.708651+00:00
-- url     : https://prove2.me/submissions/9328850c-f711-49dd-af8b-fd0de1573500

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_71.hex_32.Thm_GlobalTheory_CompanionTheory_GunrInert_norm_two_eq
import Theorems.hex_0a.hex_97.Thm_GlobalTheory_CompanionTheory_GunrInert_norm_trace_le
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
theorem _root_.solution {σ : E →ₐ[F] E} {bs : Module.Basis (Fin 2) F E} {v : HeightOneSpectrum (𝓞 F)}
    (hB : IntAt v (basisSet σ bs)) {S : Subring (Fv F v ⊗[F] E)}
    (hcar : (S : Set (Fv F v ⊗[F] E)) = Rv bs v) {c : Fv F v}
    (hc : algebraMap (Fv F v) (Fv F v ⊗[F] E) c ∈ S) : ‖c‖ ≤ 1 := by
  have h := norm_trace_le hcar hc
  rw [Algebra.trace_algebraMap_of_basis (Algebra.TensorProduct.basis (Fv F v) bs), Fintype.card_fin, two_nsmul,
    ← two_mul, norm_mul, norm_two_eq hB, one_mul] at h
  exact h
end GlobalTheory.CompanionTheory.GunrInert
