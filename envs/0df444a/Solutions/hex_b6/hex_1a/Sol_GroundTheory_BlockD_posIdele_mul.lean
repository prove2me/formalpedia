-- Prove2me | solution 1 for GroundTheory.BlockD.posIdele_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:07.446+00:00
-- url     : https://prove2.me/submissions/7d1be971-5494-4ed7-a530-8858fb3f78b9

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.BlockD
theorem _root_.solution {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    (posIdele ρ hρ : IdeleGroup K) * posIdele ρ' hρ' = posIdele (ρ * ρ') (mul_pos hρ hρ') := by
  have h := map_mul (posIdeleHom K) ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩
  rw [posIdeleHom_apply, posIdeleHom_apply, posIdeleHom_apply] at h
  rw [← h]
  rfl
end GroundTheory.BlockD
