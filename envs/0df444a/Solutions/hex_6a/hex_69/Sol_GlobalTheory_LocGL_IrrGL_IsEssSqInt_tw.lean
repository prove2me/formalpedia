-- Prove2me | solution 1 for GlobalTheory.LocGL.IrrGL.IsEssSqInt.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:28:21.06516+00:00
-- url     : https://prove2.me/submissions/021496ab-0e7a-48b2-87e5-9696a0f72f2c

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_6e.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsSquareIntegrableOfTrivial_41026cddd03fe9ef
import Definitions.hex_97.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableOfCharOne
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N t : ℕ}
open GlobalTheory.LocGL.IrrGL
namespace GlobalTheory.LocGL.IrrGL
namespace IsEssSqInt
theorem _root_.solution {x : IrrGL k} (h : x.IsEssSqInt) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (x.tw χ hχ).IsEssSqInt := by
  obtain ⟨δ, ψ, hψ, hδ, rfl⟩ := h
  exact ⟨δ, ψ * χ, hψ.mul hχ, hδ, tw_tw _ _ _ _ _⟩
end IsEssSqInt
end GlobalTheory.LocGL.IrrGL
