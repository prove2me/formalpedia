-- Prove2me | solution 1 for PositivityTheory.ThKF.ml_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:19.82453+00:00
-- url     : https://prove2.me/submissions/8e2f266b-2616-4c33-aa8e-a92fe0ba8841

import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
namespace PositivityTheory.ThKF
theorem _root_.solution {ι : Type} [Fintype ι] {Y : ι → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] (l : MultilinearMap ℂ Y Z) (S K : ∀ v, Submodule ℂ (Y v))
    (h : ∀ ψ, (∀ v, ψ v ∈ S v) → (∃ v, ψ v ∈ K v) → l ψ = 0) (ψ ψ' : ∀ v, Y v) (hψ : ∀ v, ψ v ∈ S v) (hψ' : ∀ v, ψ' v ∈ S v)
    (hk : ∀ v, ψ v - ψ' v ∈ K v) : l ψ = l ψ' := by
  have e : ψ = (ψ - ψ') + ψ' := (sub_add_cancel _ _).symm
  rw [e, l.map_add_univ, Finset.sum_eq_single ∅, Finset.piecewise_empty]
  · intro s _ hs
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hs
    refine h _ (fun u => ?_) ⟨v, by rw [Finset.piecewise_eq_of_mem _ _ _ hv]; exact hk v⟩
    by_cases hu : u ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hu]; exact sub_mem (hψ u) (hψ' u)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hu]; exact hψ' u
  · exact fun h => absurd (Finset.mem_univ _) h
end PositivityTheory.ThKF
