-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Comp.SoL.mv_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:38.953572+00:00
-- url     : https://prove2.me/submissions/042aa2c8-03b5-43fe-925c-076ba8fb1bf1

import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_08.hex_45.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_EigenKillSet
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SplitFlip_omB_mem_SB
import Theorems.hex_e1.hex_b9.Thm_PositivityTheory_KCo_IsSec_exists_gl
import Theorems.hex_b9.hex_79.Thm_PositivityTheory_KCo_exists_gl
import Theorems.hex_4e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_exists_gl
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp PositivityTheory.ThKEnd.Comp.SoL
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d d₁ : ℕ}
variable {S : Finset (Fin n)} {i : Fin n}
namespace PositivityTheory.ThKEnd.Comp.SoL
theorem _root_.solution (hi : i ∉ S) {ν α : kˣ →* ℂˣ} {N : Submodule ℂ (Matrix (Fin n) (Fin d) k → ℂ)}
    (hN : ∀ g, ∀ Φ, Sup S Φ → omB ν α g 1 Φ - Φ ∈ N) (x : kˣ) (a : S → k) {Φ : Matrix (Fin n) (Fin d) k → ℂ} (hΦ : Sup S Φ) :
    (((ν x : ℂ) * apow x ((d : ℂ) / 2)) • fun Y => Φ (mv S i x a Y)) ∈ SB (Matrix (Fin n) (Fin d) k) ∧
      (((ν x : ℂ) * apow x ((d : ℂ) / 2)) • fun Y => Φ (mv S i x a Y)) - Φ ∈ N := by
  obtain ⟨g, hg⟩ := exists_gl (d := d) hi ν α x a
  rw [← hg]
  exact ⟨omB_mem_SB ν α g 1 hΦ.1, hN g Φ hΦ⟩
end PositivityTheory.ThKEnd.Comp.SoL
