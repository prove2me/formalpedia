-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.isOpen_of_rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:52.771809+00:00
-- url     : https://prove2.me/submissions/edfb8727-27db-451e-84ac-eab58f4f4b98

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (S : Set G) (hS : ∀ g ∈ S, ∀ κ ∈ K, g * κ ∈ S) :
    IsOpen S := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun x => g * x) '' K, ?_, (isOpenMap_mul_left g) _ hK, ⟨1, K.one_mem, by simp⟩⟩
  rintro _ ⟨κ, hκ, rfl⟩
  exact hS g hg κ hκ
end GlobalTheory.CompanionTheory.UnitFL
