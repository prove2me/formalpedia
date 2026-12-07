-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpan.module_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:58.721193+00:00
-- url     : https://prove2.me/submissions/c67a66e8-948c-4640-aa09-08136eb49717

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
import Theorems.hex_9d.hex_b4.Thm_GlobalTheory_CompanionTheory_GaugeSpan_finiteModule_le_bnd
import Theorems.hex_f3.hex_b4.Thm_GlobalTheory_CompanionTheory_GaugeSpan_bnd_bdd
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP
namespace GlobalTheory.CompanionTheory.GaugeSpan
theorem _root_.solution (Ω : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)) (hΩ : IsCompact Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : IdeleGroup ℚ, (a : 𝔸[ℚ]).2 ∈ Ω → ∀ w : InfinitePlace ℚ,
      (IdeleGroup.ideleModule ℚ a : ℝ) ≤ B * (1 + ‖(a : 𝔸[ℚ]).1 w‖) := by
  obtain ⟨B, hB, h⟩ := bnd_bdd Ω hΩ
  refine ⟨B, hB, fun a ha w => ?_⟩
  have hw : w.IsReal := by
    rw [Subsingleton.elim w Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  have hinf : IdeleGroup.infiniteModule a = ‖(a : 𝔸[ℚ]).1 w‖ := by
    rw [IdeleGroup.infiniteModule, Fintype.prod_subsingleton _ w, InfinitePlace.mult, if_pos hw, pow_one]
  rw [IdeleGroup.ideleModule_apply, hinf, mul_comm]
  have h1 := (finiteModule_le_bnd a).trans (h _ ha)
  have h2 : 0 ≤ ‖(a : 𝔸[ℚ]).1 w‖ := norm_nonneg _
  nlinarith [IdeleGroup.finiteModule_pos a]
end GlobalTheory.CompanionTheory.GaugeSpan
