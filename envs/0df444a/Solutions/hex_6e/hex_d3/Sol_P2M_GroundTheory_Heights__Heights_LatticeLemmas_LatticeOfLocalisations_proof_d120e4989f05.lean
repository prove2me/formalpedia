-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_proof_d120e4989f05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:08:42.931264+00:00
-- url     : https://prove2.me/submissions/997b9931-0ddc-40b4-928d-fe8faf8d266c

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_42.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
namespace GroundTheory.Heights₂.Heights.LatticeLemmas
namespace LatticeOfLocalisations
theorem _root_.solution : LatticeOfLocalisations.Statement := by
  intro K _ _ V _ _ _ _ M₁ N N'' hN hNfin hN'' hN''fin
  obtain ⟨hfg, hspan, hloc⟩ := LatticeOfLocalisations.latticeOfLocal_spec M₁ N hN hNfin
  obtain ⟨-, -, hloc''⟩ := LatticeOfLocalisations.latticeOfLocal_spec M₁ N'' hN'' hN''fin
  refine ⟨hfg, hspan, hloc, fun h v => ?_, fun h x hx v => h v (hx v)⟩
  rw [← hloc v, ← hloc'' v]
  exact span_mono (Set.image_mono h)
end LatticeOfLocalisations
end GroundTheory.Heights₂.Heights.LatticeLemmas
