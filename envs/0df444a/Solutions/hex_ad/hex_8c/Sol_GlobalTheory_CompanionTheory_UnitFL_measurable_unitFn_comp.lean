-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.measurable_unitFn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:27:23.454448+00:00
-- url     : https://prove2.me/submissions/221591f8-342e-40ca-808b-6db1a866f6a9

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_3d.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_mem__6cc3a09cef84
import Theorems.hex_f7.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
import Theorems.hex_5a.hex_50.Thm_GlobalTheory_CompanionTheory_UnitFL_isOpen_of_rightInv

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
theorem _root_.solution {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (f : G → GL (Fin n) F)
    (hf : ∀ g, ∀ κ ∈ K, f g ∈ unitGL (n := Fin n) F → f (g * κ) ∈ unitGL (n := Fin n) F) :
    Measurable (fun g => unitFn (n := Fin n) F (f g)) := by
  have hS : IsOpen (f ⁻¹' ((unitGL (n := Fin n) F : Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F))) :=
    isOpen_of_rightInv K hK _ (fun g hg κ hκ => hf g κ hκ hg)
  have e : (fun g => unitFn (n := Fin n) F (f g)) =
      (f ⁻¹' ((unitGL (n := Fin n) F : Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F))).indicator 1 := by
    funext g
    by_cases hg : f g ∈ unitGL (n := Fin n) F
    · rw [unitFn_of_mem' hg]
      exact (Set.indicator_of_mem (show g ∈ f ⁻¹' ((unitGL (n := Fin n) F : Subgroup (GL (Fin n) F)) :
        Set (GL (Fin n) F)) from hg) (1 : G → ℝ≥0∞)).symm
    · rw [unitFn_of_notMem' hg]
      exact (Set.indicator_of_notMem (show g ∉ f ⁻¹' ((unitGL (n := Fin n) F : Subgroup (GL (Fin n) F)) :
        Set (GL (Fin n) F)) from hg) (1 : G → ℝ≥0∞)).symm
  rw [e]
  exact measurable_one.indicator hS.measurableSet
end GlobalTheory.CompanionTheory.UnitFL
