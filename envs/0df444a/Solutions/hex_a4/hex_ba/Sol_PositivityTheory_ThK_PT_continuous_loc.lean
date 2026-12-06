-- Prove2me | solution 1 for PositivityTheory.ThK.PT.continuous_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:22.360741+00:00
-- url     : https://prove2.me/submissions/6e3b5446-8825-47b7-a958-f4fc0744d79d

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_22.hex_4c.Thm_GlobalTheory_LFun_InertChart_continuous_complEquiv
import Theorems.hex_33.hex_c7.Thm_GlobalTheory_LFun_continuous_locIdele
import Theorems.hex_cd.hex_fe.Thm_PositivityTheory_ThK_PT_locChar_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
namespace InertChart
end InertChart
end GlobalTheory.LFun
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
theorem solution (hw : IsInertAt F E v w) {χ : Chr F E} (hχ : Continuous χ) {χv : (Ev E v)ˣ →* Circle}
    (H : IsLocChar χ v χv) : Continuous χv := by
  have h := (under_eq_iff hw w).2 rfl
  rw [show (χv : _ → Circle) = _ from funext (locChar_eq hw h H)]
  exact hχ.comp ((continuous_locIdele w).comp (Continuous.units_map _ (continuous_complEquiv hw h).1))
