-- Prove2me | solution 1 for GlobalTheory.UnitLSeg.stab_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:32.586901+00:00
-- url     : https://prove2.me/submissions/ed5bed10-1e8e-4843-ac04-2cba89e210d7

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrableStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_eb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySegmentOfCentralUnit
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.UnitLSeg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.UnitLSeg
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (χ : kˣ →* ℂˣ) (l : Module.Dual ℂ V) :
    stabForm π l ⊓ (detChar (Fin N) χ).ker ≤ stabForm (twist π (detChar (Fin N) χ)) l := by
  intro g ⟨h1, h2⟩
  have h2' : detChar (Fin N) χ g = 1 := h2
  change l ∘ₗ π g = l at h1
  change l ∘ₗ twist π (detChar (Fin N) χ) g = l
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, twist_apply, h2', Units.val_one, one_smul, ← LinearMap.comp_apply, h1]
end GlobalTheory.UnitLSeg
