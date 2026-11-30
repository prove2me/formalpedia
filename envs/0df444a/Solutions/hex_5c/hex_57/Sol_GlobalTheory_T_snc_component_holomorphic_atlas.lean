-- Prove2me | solution 1 for GlobalTheory.T.snc_component_holomorphic_atlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:32.827631+00:00
-- url     : https://prove2.me/submissions/abd34e29-9ffd-47c8-9034-051da05752ea

import Mathlib
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlasStatement
import Theorems.hex_02.hex_49.Thm_GlobalTheory_SNCComp_CompAtlas_exists_isSNCAtlas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas (n + 1) Y) (X : Type) [TopologicalSpace X] (μ : Y → X) (q r : ℕ)
    (L : Fin q → LocPot X) (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ),
    IsJointSNC B μ L t W e → ∀ k, ∃ C : FinHolAtlas n (W k), HoloMap C B Subtype.val ∧
      GlobalTheory.SNCComp.IsSNCAtlas B μ L t W e k C := by
  first | exact @GlobalTheory.SNCComp.CompAtlas.exists_isSNCAtlas | exact GlobalTheory.SNCComp.CompAtlas.exists_isSNCAtlas | (intros; apply GlobalTheory.SNCComp.CompAtlas.exists_isSNCAtlas <;> assumption)
end _root_.GlobalTheory.T
