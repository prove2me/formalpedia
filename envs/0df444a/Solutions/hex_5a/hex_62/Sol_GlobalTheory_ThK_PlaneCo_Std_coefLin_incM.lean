-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneCo.Std.coefLin_incM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:54:02.454273+00:00
-- url     : https://prove2.me/submissions/a9919825-5bd5-4695-b2da-9e0779618695

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionDerivativeGlueCommute
import Theorems.hex_96.hex_d1.Thm_GlobalTheory_ThK_PlaneCo_Std_incM_mul
import Theorems.hex_7d.hex_94.Thm_GlobalTheory_ThK_PlaneCo_Std_incM_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.Std
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.PlaneCo.Std
theorem _root_.solution {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (u : Matrix (Fin n) (Fin d) E) :
    coefLin (F := F) H H' (incM F u) = incM F (planeCoef H * u * (planeCoef H')ᵀ) := by
  show incM F (planeCoef H) * incM F u * (incM F (planeCoef H'))ᵀ = _
  rw [incM_mul, incM_mul, incM_transpose]
end GlobalTheory.ThK.PlaneCo.Std
