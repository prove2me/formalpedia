-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.exact_dual_frame_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:46.490802+00:00
-- url     : https://prove2.me/submissions/00f22000-4288-49bc-ad59-a35a570cc52f

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_98.hex_38.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_hyperbolic_matrix_sq_eq_one
import Theorems.hex_7a.hex_ee.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_hyperbolic_matrix_integral
import Theorems.hex_32.hex_7d.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_frame_core
import Theorems.hex_55.hex_0a.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_reference_frame_mem_lattice
import Theorems.hex_e2.hex_8e.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_reference_frame_gram_congruence
import Theorems.hex_7c.hex_7b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_uR_cong
import Theorems.hex_1f.hex_6d.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_reference_frame_beta_orthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open LeviFramePf
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) : FrameOfS X u := by
  unfold FrameOfS SIdem DualFrame IsDualFrame
  intro hS
  obtain ⟨ε, hεO, hεε, hσε, h1ε, hU⟩ := hS
  obtain ⟨η, b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := lf_frame_core X.B.I X.B.g hεO hεε hσε h1ε hU
    (lfUR X u) (referenceFrameFamily X) (hyperbolicMinusOneMatrix _ D.R.rS) (hyperbolic_matrix_integral X.B.I D.R.rS) (hyperbolic_matrix_sq_eq_one _ D.R.rS) (reference_frame_mem_lattice X)
    (lf_uR_cong X u hεO hU) (reference_frame_gram_congruence X) X.ew X.bw X.bwd X.ew_idem X.ew_int X.vectorsInLattice.2.2 X.bw_w X.bwd_w
    X.bw_dual (reference_frame_beta_orthogonal X)
  refine ⟨η, b, d, h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
  intro y hy i
  unfold fixV at hy
  rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hy
  · exact h7 (Sum.inl (Sum.inl a)) i
  · exact h7 (Sum.inl (Sum.inr a)) i
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h7 (Sum.inr ()) i
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
