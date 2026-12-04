-- Prove2me | solution 1 for GlobalTheory.Orb.IsTestArchGX.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:12:48.478222+00:00
-- url     : https://prove2.me/submissions/9e0d73d5-2634-4c4b-a133-08663b04c12e

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_33.hex_04.Thm_GlobalTheory_Orb_ccArch_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [instance] TypeData.acg TypeData.mod TypeData.fd
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
variable {M} {μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)} {μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)}
namespace GlobalTheory.Orb
namespace IsTestArchGX
theorem _root_.solution {fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ} (h : IsTestArchGX M μa fa)
    (w : InfinitePlace D.host.F) : fa w ∈ CcArch D.sp.cm.sig V.gram w := by
  obtain ⟨ρ, rfl⟩ := (placeOf_bijective D).2 w
  have := (M.ds ρ).1
  exact ccArch_eq (isCMExt_host D) (embOverOf D ρ) ▸ (h ρ).mem
end IsTestArchGX
end GlobalTheory.Orb
