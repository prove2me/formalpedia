-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Sel.psi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:44:58.270125+00:00
-- url     : https://prove2.me/submissions/8d74936c-e4dd-490a-847d-45e83e024e94

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
import Theorems.hex_e3.hex_11.Thm_Formalism_MainNotions_N_K_Sel_psi_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
variable {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G]
  {M W : Type} [AddCommGroup M] [Module O M] [AddCommGroup W] [Module O W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousConstSMul O W]
  (ρM : Representation O G M) (ρW : Representation O G W) (φ : M ≃ₗ[O] W)
  (hφ : ∀ g m, φ (ρM g m) = ρW g (φ m))
include hφ
namespace Formalism.MainNotions.N.K.Sel
theorem _root_.solution : Function.Injective (psi ρM ρW φ hφ) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, psi_mk, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  obtain ⟨m, hm⟩ := hx
  show f.1 ∈ ReciprocityTheory.Gal.B1 ρW
  rw [ReciprocityTheory.Gal.mem_coboundaries1]
  refine ⟨φ m, fun g => ?_⟩
  have h2 : φ.symm (f.1 g) = ρM g m - m := by
    first
    | exact (congrFun hm g).symm
    | exact hm g
    | exact (hm g).symm
    | exact congrFun hm g
  rw [← hφ, ← map_sub, ← h2, LinearEquiv.apply_symm_apply]
end Formalism.MainNotions.N.K.Sel
