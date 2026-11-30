-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.tsum_indicator_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:42:58.14304+00:00
-- url     : https://prove2.me/submissions/cbcbc225-04f3-42ff-817f-06526b1fae41

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Theorems.hex_61.hex_03.Thm_GlobalTheory_CompanionTheory_QuotUnfold_existsUnique_subgroupOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
theorem _root_.solution {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (hle : Γ₀ ≤ Γ) (hD : ∀ g : G, ∃! h : Γ₀, (h : G) * g ∈ D) (f : G → M)
    (hf : ∀ h ∈ Γ₀, ∀ g, f (h * g) = f g) (y : G) :
    ∑' s : Γ₀.subgroupOf Γ, D.indicator f (((s : Γ) : G) * y) = f y := by
  obtain ⟨s₀, hs₀, hu⟩ := existsUnique_subgroupOf hle hD y
  rw [tsum_eq_single s₀ (fun s hs => indicator_of_notMem (fun hm => hs (hu s hm)) _),
    indicator_of_mem hs₀]
  exact hf _ (Subgroup.mem_subgroupOf.1 s₀.2) y
end GlobalTheory.CompanionTheory.QuotUnfold
