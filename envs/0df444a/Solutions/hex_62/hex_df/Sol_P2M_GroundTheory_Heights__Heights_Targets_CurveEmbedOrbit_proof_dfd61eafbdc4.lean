-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_proof_dfd61eafbdc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:16:50.762969+00:00
-- url     : https://prove2.me/submissions/8622fa7d-31e0-4fa0-b571-473d80b6eb85

import Mathlib
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_b3.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveEmbedOrbit
import Theorems.hex_4a.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_refl_e080996e1847
import Theorems.hex_29.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6
import Theorems.hex_0b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_trans_8a1913ca39a3
import Theorems.hex_6e.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_6b.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_exists_sameOrbit_b15cef2fffa3
import Theorems.hex_7b.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_mem_mcPts_7826df737378
import Theorems.hex_a7.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Targets_exists_chart_69e894168a06
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
open CurveEmbedOrbit
namespace GroundTheory.Heights₂.Heights.Targets
namespace CurveEmbedOrbit
theorem _root_.solution : CurveEmbedOrbit.Statement := by
  intro K _ ι _ Ω _ y R hP hB hR hRu
  classical
  obtain ⟨j, -, hj⟩ := exists_chart hP
  have hex : ∀ t : R, ∃ σ : Ω →+* ℂ, SameOrbit (t : (Σ k, ι k) → ℂ) (fun p => σ (y p)) :=
    fun t => CurveOrbit.exists_sameOrbit hP hB (hR t t.2)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro t s hts
    have h1 : SameOrbit (t : (Σ k, ι k) → ℂ) s :=
      sameOrbit_trans (hf t) (by rw [hts]; exact sameOrbit_symm (hf s))
    exact Subtype.ext ((hRu t (hR t t.2)).unique ⟨t.2, sameOrbit_refl _⟩ ⟨s.2, h1⟩)
  have hsurj : Function.Surjective f := by
    intro τ
    obtain ⟨t, ⟨htR, hzt⟩, -⟩ := hRu _ (CurveOrbit.mem_mcPts τ y hj)
    exact ⟨⟨t, htR⟩, eq_of_sameOrbit hB
      (sameOrbit_trans (sameOrbit_symm (hf ⟨t, htR⟩)) (sameOrbit_symm hzt))⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
end CurveEmbedOrbit
end GroundTheory.Heights₂.Heights.Targets
