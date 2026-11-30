-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.isCuspFun_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:35:34.893787+00:00
-- url     : https://prove2.me/submissions/a4606bad-b95c-4d34-8234-d3c42cf726cb

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_cb.hex_c8.Thm_GlobalTheory_AutFunCompare_integrableOn_constTerm
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_AutFunCompare_GQ_eq
import Theorems.hex_7a.hex_71.Thm_GlobalTheory_AutFunCompare_mem_cuspidal_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (φ : Formalism.L2.Theta.GA D V → ℂ) (hc : Continuous φ) (hl : ∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) :
    IsCuspFun V φ ↔ φ ∈ cuspidal D.sp.cm V := by
  rw [mem_cuspidal_iff]
  rw [GQ_eq] at hl
  exact ⟨fun h => ⟨h, fun W hW μ hμ 𝓕 h𝓕 g => integrableOn_constTerm D.sp.cm V W hW φ hc hl μ hμ 𝓕 h𝓕 g⟩,
    fun h => h.1⟩
end GlobalTheory.AutFunCompare
