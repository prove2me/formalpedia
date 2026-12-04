-- Prove2me | solution 1 for GlobalTheory.Mem.AutConj.isZFiniteAt_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:29:58.622129+00:00
-- url     : https://prove2.me/submissions/a5a3607a-efb0-4517-b4d6-c8ab213118db

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
import Theorems.hex_2e.hex_29.Thm_GlobalTheory_Mem_AutConj_conjWord_center
import Theorems.hex_8e.hex_d2.Thm_GlobalTheory_Mem_AutConj_envDer_star
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_Mem_AutConj_finiteDimensional_span_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AutConj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.SmoothForms
variable {D : D7} {θ : InfF D} {V : HSp D}
namespace GlobalTheory.Mem.AutConj
theorem _root_.solution {e : LieInf V → GA D V} {τ : D.what₂.Tau} {φ : GA D V → ℂ} (h : IsZFiniteAt V e τ φ) :
    IsZFiniteAt V e τ (star φ) := by
  refine finiteDimensional_span_star h ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨conjWord w, conjWord_center τ hw, by rw [envDer_star, star_star]⟩
end GlobalTheory.Mem.AutConj
