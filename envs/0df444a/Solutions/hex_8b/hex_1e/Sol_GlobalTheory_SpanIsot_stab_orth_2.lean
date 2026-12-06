-- Prove2me | solution 2 for GlobalTheory.SpanIsot.stab_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:00.630881+00:00
-- url     : https://prove2.me/submissions/319833f9-54c7-4dec-a39f-c389bf1e5691

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Theorems.hex_c1.hex_84.Thm_GlobalTheory_SpanIsot_rho_inv_apply
import Theorems.hex_45.hex_08.Thm_Formalism_IndefR_CxPass_LevelOperators_rho_inv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SpanIsot
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
include hunit
namespace GlobalTheory.SpanIsot
theorem _root_.solution {W : Submodule ℂ V} (hW : Stab ρ W) : Stab ρ Wᗮ := by
  intro g v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← rho_inv_apply ρ g u, hunit]
  exact hv _ (hW _ _ hu)
end GlobalTheory.SpanIsot
