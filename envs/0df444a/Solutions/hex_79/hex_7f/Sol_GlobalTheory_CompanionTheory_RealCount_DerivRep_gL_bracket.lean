-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.gL_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:13.635976+00:00
-- url     : https://prove2.me/submissions/9465f1ba-e6f7-444f-a7a1-74ec5db26c23

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_4c.hex_15.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_bracket_skew
import Theorems.hex_8e.hex_e1.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_gL_skew
import Theorems.hex_2e.hex_81.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dA_bracket
import Theorems.hex_1e.hex_a1.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_decomp
import Theorems.hex_87.hex_3b.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_expand
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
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
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution (hρ : Continuous ρ) (Z W : (Mn n)) :
    gL (ρ := ρ) hρ (Z * W - W * Z) = gL hρ Z * gL hρ W - gL hρ W * gL hρ Z := by
  have key : ∀ {X Y : (Mn n)}, Xᴴ = -X → Yᴴ = -Y →
      gL (ρ := ρ) hρ (X * Y - Y * X) = gL hρ X * gL hρ Y - gL hρ Y * gL hρ X := by
    intro X Y hX hY
    rw [gL_skew hρ (bracket_skew hX hY), gL_skew hρ hX, gL_skew hρ hY, dA_bracket hρ hX hY]
  obtain ⟨P, Q, hP, hQ, rfl⟩ := decomp Z
  obtain ⟨P', Q', hP', hQ', rfl⟩ := decomp W
  have e1 : gL (ρ := ρ) hρ (P + Complex.I • Q) = gL hρ P + Complex.I • gL hρ Q := by rw [map_add, map_smul]
  have e2 : gL (ρ := ρ) hρ (P' + Complex.I • Q') = gL hρ P' + Complex.I • gL hρ Q' := by rw [map_add, map_smul]
  rw [expand P Q P' Q', e1, e2, expand (gL hρ P) (gL hρ Q) (gL hρ P') (gL hρ Q'), map_add, map_add, map_add,
    map_smul, map_smul, map_smul, key hP hP', key hP hQ', key hQ hP', key hQ hQ']
end GlobalTheory.CompanionTheory.RealCount.DerivRep
