-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_shear_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:36.477704+00:00
-- url     : https://prove2.me/submissions/a0f0fb1e-5df0-4032-ae0a-09b71b562525

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
import Theorems.hex_97.hex_c1.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_blockEntry
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {k : ℕ} (B : LowPos n k → 𝔸[K])
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution : Continuous (shear B).symm :=
  continuous_pi fun u => (continuous_apply u.1.2).comp ((continuous_apply u.1.1).comp
    (continuous_blockEntry.matrix_mul continuous_const))
end GroundTheory.Automorphic.FourierWhittaker
