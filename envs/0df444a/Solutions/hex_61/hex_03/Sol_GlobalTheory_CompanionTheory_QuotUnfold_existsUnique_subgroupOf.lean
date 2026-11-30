-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.existsUnique_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:50:52.336992+00:00
-- url     : https://prove2.me/submissions/9a1c0bff-97c1-4742-959d-75842fdebcf9

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] {Γ Γ₀ : Subgroup G} {D : Set G}
namespace GlobalTheory.CompanionTheory.QuotUnfold
theorem _root_.solution (hle : Γ₀ ≤ Γ) (hD : ∀ g : G, ∃! h : Γ₀, (h : G) * g ∈ D) (y : G) :
    ∃! s : Γ₀.subgroupOf Γ, (((s : Γ) : G)) * y ∈ D := by
  obtain ⟨h, hh, hu⟩ := hD y
  refine ⟨⟨⟨h, hle h.2⟩, Subgroup.mem_subgroupOf.2 h.2⟩, hh, fun s hs => ?_⟩
  have := hu ⟨((s : Γ) : G), Subgroup.mem_subgroupOf.1 s.2⟩ hs
  have h2 : ((s : Γ) : G) = h := congrArg Subtype.val this
  exact Subtype.ext (Subtype.ext h2)
end GlobalTheory.CompanionTheory.QuotUnfold
