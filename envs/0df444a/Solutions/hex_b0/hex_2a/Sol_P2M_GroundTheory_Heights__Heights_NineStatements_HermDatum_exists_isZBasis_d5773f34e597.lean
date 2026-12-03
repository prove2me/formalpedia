-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:31:12.972391+00:00
-- url     : https://prove2.me/submissions/fbea2381-a64f-43f7-9669-38da9256f087

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace HermDatum
theorem _root_.solution (A : HermDatum Em Ψ N j) {I : Submodule (𝓞 Em) (Fin N → Em)}
    (hI : I ≤ A.L) : ∃ m, ∃ b : Fin m → Fin N → Em, IsZBasis I b := by
  classical
  have hL : IsNoetherian ℤ (A.L.restrictScalars ℤ) := isNoetherian_of_fg_of_noetherian _ A.fg
  have hJ : IsNoetherian ℤ (I.restrictScalars ℤ) :=
    isNoetherian_of_le (s := I.restrictScalars ℤ) (t := A.L.restrictScalars ℤ) hI
  have hfin : Module.Finite ℤ (I.restrictScalars ℤ) := inferInstance
  have htf : Module.IsTorsionFree ℤ (I.restrictScalars ℤ) := inferInstance
  have hfree : Module.Free ℤ (I.restrictScalars ℤ) := Module.free_of_finite_type_torsion_free'
  let B := Module.finBasis ℤ (I.restrictScalars ℤ)
  have hspan : Submodule.span ℤ (Set.range fun k => (B k : Fin N → Em)) = I.restrictScalars ℤ := by
    have e : (Set.range fun k => (B k : Fin N → Em)) = (I.restrictScalars ℤ).subtype '' Set.range B :=
      Set.range_comp _ _
    rw [e, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
  have hli : LinearIndependent ℤ ((I.restrictScalars ℤ).subtype ∘ B) :=
    B.linearIndependent.map' (I.restrictScalars ℤ).subtype (Submodule.ker_subtype _)
  refine ⟨_, fun k => (B k : Fin N → Em), hli, fun v => ?_⟩
  rw [hspan]
  rfl
end HermDatum
end GroundTheory.Heights₂.Heights.NineStatements
