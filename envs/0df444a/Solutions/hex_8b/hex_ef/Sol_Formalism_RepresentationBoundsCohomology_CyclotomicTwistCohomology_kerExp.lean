-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.kerExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:25:21.958522+00:00
-- url     : https://prove2.me/submissions/97ff3e28-1c20-456f-b51a-b3073dd36cdc

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatKerExp := by
  intro F _ HV Tg _ _ _ _ _ _ ex Hf δ S c hc hS hval hdim ⟨Lu, hLf, hLk, hLd⟩ z hz
  have hsurj : LinearMap.range ex = ⊤ := by
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro y hy
    obtain ⟨z, hz⟩ := hval y hy
    refine ⟨c⁻¹ • z, ?_⟩
    rw [map_smul, hz, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hrn := LinearMap.finrank_range_add_finrank_ker ex
  rw [hsurj, finrank_top, hdim] at hrn
  have hk : Module.finrank F (LinearMap.ker ex) = δ := by omega
  have : Lu = LinearMap.ker ex := Submodule.eq_of_le_of_finrank_eq hLk (by rw [hLd, hk])
  exact hLf (this ▸ (LinearMap.mem_ker.mpr hz))
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
