-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__quotientClass_surjective_cc69d3b68922
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:04:36.085564+00:00
-- url     : https://prove2.me/submissions/cb461b39-6e65-40b0-b81b-f638984832af

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
import Theorems.hex_5f.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a
import Theorems.hex_b9.hex_5a.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_orth_isotropic_a0fdcc1ed827


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include hT hz
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (q : WbQ D F0) : ∃ w c, q = quotientClass D u F0 he w c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, c, h⟩ := exists_decomp_orth_isotropic D u hT F0 he hz x.1 ((mem_perpS_iff_mem_orth D u F0 _).1 x.2)
  refine ⟨w, c, ?_⟩
  unfold quotientClass
  rw [Submodule.Quotient.eq]
  exact h
end Formalism.MainNotions.BridgeLemma₂
