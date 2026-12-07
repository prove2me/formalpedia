-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormFib.continuous_nfib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:18.272125+00:00
-- url     : https://prove2.me/submissions/14fd30a0-d0d7-42ca-8034-a804d8ab2ac0

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Theorems.hex_b3.hex_76.Thm_GlobalTheory_CompanionTheory_NormFib_nfib_normUnits
import Theorems.hex_ba.hex_6b.Thm_GlobalTheory_CompanionTheory_NormFib_nfib_eq_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_CompanionTheory_NormLocal_isOpenMap_normUnits_of_isOpen_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
namespace GlobalTheory.CompanionTheory.NormFib
theorem _root_.solution [ValuativeExtension F E] [FiniteDimensional F E]
    (hO : IsOpen ((normUnits F E).range : Set Fˣ)) {f : E → ℂ}
    (hf : Continuous (fun x : Eˣ => f x))
    (hinv : ∀ (x : E) (u : Eˣ), Algebra.norm F (u : E) = 1 → f (x * u) = f x) :
    Continuous (nfib E f : Fˣ → ℂ) := by
  have hopen : IsOpenMap (normUnits F E) := GlobalTheory.CompanionTheory.NormLocal.isOpenMap_normUnits_of_isOpen_range hO
  have hC : IsClosed ((normUnits F E).range : Set Fˣ) := Subgroup.isClosed_of_isOpen _ hO
  refine continuous_def.2 fun S hS => isOpen_iff_mem_nhds.2 fun a ha => ?_
  by_cases hr : a ∈ (normUnits F E).range
  · obtain ⟨x, rfl⟩ := hr
    have hV : IsOpen (normUnits F E '' ((fun x : Eˣ => f x) ⁻¹' S)) := hopen _ (hS.preimage hf)
    refine Filter.mem_of_superset (hV.mem_nhds ⟨x, ?_, rfl⟩) ?_
    · have : nfib E f (normUnits F E x) ∈ S := ha
      rwa [nfib_normUnits hinv] at this
    · rintro _ ⟨y, hy, rfl⟩
      show nfib E f (normUnits F E y) ∈ S
      rwa [nfib_normUnits hinv]
  · refine Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hr) fun b hb => ?_
    have h0 : (0 : ℂ) ∈ S := by
      have : nfib E f a ∈ S := ha
      rwa [nfib_eq_zero hr] at this
    show nfib E f b ∈ S
    rwa [nfib_eq_zero hb]
end GlobalTheory.CompanionTheory.NormFib
