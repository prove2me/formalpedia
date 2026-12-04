-- Prove2me | solution 1 for Formalism.L2.Col.hfs_mem_maxGen_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:57.279205+00:00
-- url     : https://prove2.me/submissions/6690e3bd-bded-40ae-adcf-4783a147261d

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution {g : Module.End L W} (c a : L) {v : W} (hg : v ∈ g.maxGenEigenspace a) :
    v ∈ (c • g).maxGenEigenspace (c * a) := by
  rw [Module.End.mem_maxGenEigenspace] at hg ⊢
  obtain ⟨k, hk⟩ := hg
  refine ⟨k, ?_⟩
  have e : c • g - (c * a) • (1 : Module.End L W) = c • (g - a • (1 : Module.End L W)) := by
    rw [smul_sub, mul_smul]
  rw [e, _root_.smul_pow, LinearMap.smul_apply, hk, smul_zero]
end Formalism.L2.Col
