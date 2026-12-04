-- Prove2me | solution 1 for Formalism.IndefR.ModelConjugation.model_hc_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:27.913773+00:00
-- url     : https://prove2.me/submissions/70e9c4f3-0239-4631-ad85-fd42a18d60bf

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_b4.hex_84.Thm_Formalism_IndefR_ModelConjugation_isEnum_unique
import Theorems.hex_59.hex_89.Thm_Formalism_IndefR_ModelConjugation_rank_zeroth_component_eq
import Theorems.hex_8c.hex_34.Thm_Formalism_IndefR_DiscreteSeriesPlaces_exists_enumB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution (D : D7) (h : ℝ) (hN : D.NodeGap h) (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0))
    (τ : D.what₂.Tau) : Formalism.QuantumDeterminants.IsHCParam (M.lam τ) ∧ Formalism.QuantumDeterminants.GapAtLeast (M.ε τ) (M.lam τ) h := by
  obtain ⟨lam, ε, hen, hhc, hgap, -, -⟩ := DiscreteSeriesPlaces.exists_enumB D h hN τ _ (rank_zeroth_component_eq D)
  obtain ⟨e1, e2⟩ := isEnum_unique (M.enum τ) hen
  rw [e1, e2]
  exact ⟨hhc, hgap⟩
end Formalism.IndefR.ModelConjugation
