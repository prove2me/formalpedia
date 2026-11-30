-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.mov_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:32.988192+00:00
-- url     : https://prove2.me/submissions/31a7439a-5616-471d-8be1-093b17a7a435

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_2f.hex_22.Thm_P2M_GlobalTheory_Ker_MovLev_idem_int__1cc61f610a8e
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_Ker_MovLev_hat_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution {m₁ m₂ : Matrix (Fin k) (Fin k) (AfE D)} {Λ L : Lt D.host.E k} {I : Ideal (𝓞 D.host.F)}
    (h : IsMov (m₁ * m₂) Λ L) (h₁ : ∀ u, lf (idem I) • (m₁ *ᵥ u) = lf (idem I) • u)
    (h₂ : ∀ u, lf (1 - idem I) • (m₂ *ᵥ u) = lf (1 - idem I) • u)
    (a : ∀ z ∈ hatV L, lf (idem I) • z ∈ hatV Λ) (b : ∀ z ∈ hatV Λ, lf (idem I) • z ∈ hatV L) : IsMov m₁ Λ L := by
  have d (z : Fin k → AfE D) : lf (idem I) • z + lf (1 - idem I) • z = z := by
    rw [← add_smul, ← map_add, add_sub_cancel, map_one, one_smul]
  have key (u : Fin k → AfE D) : lf (1 - idem I) • (m₁ *ᵥ u) = lf (1 - idem I) • ((m₁ * m₂) *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h₂]
  intro w
  constructor
  · intro hw
    obtain ⟨u, hu, e⟩ := (h w).1 hw
    refine ⟨lf (idem I) • w + lf (1 - idem I) • u, add_mem (a w hw) (hat_int (idem_int' I) hu), ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁, key, ← e, d]
  · rintro ⟨u, hu, rfl⟩
    rw [← d (m₁ *ᵥ u), h₁, key]
    exact add_mem (b u hu) (hat_int (idem_int' I) ((h _).2 ⟨u, hu, rfl⟩))
end GlobalTheory.Ker.MovLev
