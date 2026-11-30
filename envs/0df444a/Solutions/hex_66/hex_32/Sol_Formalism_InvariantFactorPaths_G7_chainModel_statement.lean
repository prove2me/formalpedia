-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.chainModel_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:30:05.386684+00:00
-- url     : https://prove2.me/submissions/78ecc44d-52d6-49ff-838d-3870319b418b

import Mathlib
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_2d.hex_76.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WChain
import Theorems.hex_8a.hex_f2.Thm_Formalism_InvariantFactorPaths_G7_exists_isometric_ext_root
import Theorems.hex_27.hex_02.Thm_Formalism_InvariantFactorPaths_G7_omOK_one
import Theorems.hex_be.hex_ad.Thm_Formalism_InvariantFactorPaths_G7_BetaNonVacuous_of
import Theorems.hex_8e.hex_44.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_logRescale
import Theorems.hex_e5.hex_eb.Thm_Formalism_InvariantFactorPaths_G7_Top_gcIsBeta
import Theorems.hex_ce.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_Top_gcUnique
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_9b.hex_83.Thm_Formalism_InvariantFactorPaths_G7_Top_logRescale
import Theorems.hex_a9.hex_4b.Thm_Formalism_InvariantFactorPaths_G7_modelExists_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
namespace Formalism.InvariantFactorPaths.G7
theorem _root_.solution : ChainModel := by
  intro p _ hp2
  obtain ⟨K0, i1, h1, h2, h3, σ, F, be, hσ, hζ, hF, hbe, hne⟩ :=
    BetaNonVacuous_of modelExists_statement Top.lawExists Top.gcIsBeta Top.gcUnique p hp2
  obtain ⟨K, i2, k1, k2, j, ϖ, hj, hϖ⟩ := exists_isometric_ext_root K0 p hσ.1 hσ.2.2.1
  have hpK : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast j, hj, hσ.2.2.1]
  obtain ⟨-, -, μ, hμ0, -, hμ, -, -⟩ := Top.logRescale K p ϖ hσ.1 hpK hϖ
  exact ⟨K0, i1, h1, h2, h3, σ, F, be, K, i2, k1, k2, j, ϖ, μ, hσ, hζ, hF, hbe, hne, hj, hϖ, hμ0, hμ,
    omOK_one K p⟩
end Formalism.InvariantFactorPaths.G7
