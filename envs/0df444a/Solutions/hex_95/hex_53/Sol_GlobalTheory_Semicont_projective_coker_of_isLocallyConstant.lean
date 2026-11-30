-- Prove2me | solution 1 for GlobalTheory.Semicont.projective_coker_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:23.279234+00:00
-- url     : https://prove2.me/submissions/ba49bb1c-4ace-4df7-9237-723aa7b18591

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_0f.hex_6c.Thm_GlobalTheory_Semicont_projective_of_isLocallyConstant_finrank_fiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution [IsReduced R] [Module.Finite R M₀]
    [Module.Finite R M₁] [Module.Projective R M₁] [Module.Finite R M₂] [Module.Projective R M₂]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.ker (g.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (f.baseChange p.asIdeal.ResidueField)).submoduleOf
          (LinearMap.ker (g.baseChange p.asIdeal.ResidueField)))) :
    Module.Projective R (M₁ ⧸ LinearMap.range f) ∧ Module.Projective R (M₂ ⧸ LinearMap.range g) := by
  have := Module.finitePresentation_of_projective R M₁
  have := Module.finitePresentation_of_projective R M₂
  have : Module.FinitePresentation R (M₁ ⧸ LinearMap.range f) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range f)
  have : Module.FinitePresentation R (M₂ ⧸ LinearMap.range g) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range g)
  constructor
  all_goals
    refine projective_of_isLocallyConstant_finrank_fiber
      ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
    filter_upwards [eventually_finrank_fiber_le (M := M₁ ⧸ LinearMap.range f) p,
      eventually_finrank_fiber_le (M := M₂ ⧸ LinearMap.range g) p,
      (isLocallyConstant_finrank_fiber M₂).eventually_eq p, h.eventually_eq p] with q h1 h2 h3 h6
    have h4 := finrank_baseChange_homology_add p.asIdeal.ResidueField f g hfg
    have h5 := finrank_baseChange_homology_add q.asIdeal.ResidueField f g hfg
    omega
end GlobalTheory.Semicont
