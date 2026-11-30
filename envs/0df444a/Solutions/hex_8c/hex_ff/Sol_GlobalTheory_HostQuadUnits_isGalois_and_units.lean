-- Prove2me | solution 1 for GlobalTheory.HostQuadUnits.isGalois_and_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:01.232133+00:00
-- url     : https://prove2.me/submissions/e16b74f7-6fb5-450d-948a-d0c9611ade08

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Definitions.hex_c3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsBasisEmbedding
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOne
import Theorems.hex_42.hex_a8.Thm_GlobalTheory_HostQuadUnits_four_lt_d
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_67.hex_a8.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_discr_K
import Theorems.hex_ea.hex_d2.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_finrank_K
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_QuadraticZeta_unit_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.HostQuadUnits
namespace GlobalTheory.HostQuadUnits
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    IsGalois ℚ D.host.K ∧ ∀ u : (𝓞 D.host.K)ˣ, u = 1 ∨ u = -1 := by
  have h2 : Module.finrank ℚ D.host.K = 2 := Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.finrank_K D
  refine ⟨?_, fun u => ?_⟩
  · haveI : Algebra.IsQuadraticExtension ℚ D.host.K := ⟨h2⟩
    infer_instance
  · let σ : D.host.K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := D.host.K)).toRingHom
    exact GlobalTheory.QuadraticZeta.unit_eq h2 (Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.discr_K D) σ (four_lt_d D) u
end GlobalTheory.HostQuadUnits
