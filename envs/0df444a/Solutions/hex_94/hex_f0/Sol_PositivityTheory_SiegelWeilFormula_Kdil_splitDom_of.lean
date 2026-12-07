-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.splitDom_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:46.979031+00:00
-- url     : https://prove2.me/submissions/0868ce82-a818-4dc3-bb19-abe6bd86ffd9

import Definitions.hex_94.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_ThetaPtOf
import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_d1.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_SplitDomOf
import Theorems.hex_80.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Kdil_isSw_gauss
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f3.hex_65.Thm_PositivityTheory_SiegelWeilFormula_KFock_away_inv
import Theorems.hex_5f.hex_18.Thm_PositivityTheory_SiegelWeilFormula_KFock_tens_mem
import Theorems.hex_70.hex_94.Thm_PositivityTheory_SiegelWeilFormula_Kdil_om_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution (hT : TAll) (hAw : AwayAct) (hD : DecompW) : SplitDom := by
  intro F E _ _ _ _ _ σ d R w L hL Ψ hΨ g
  obtain ⟨x, y₀, hg, hx⟩ := hD F E σ d R w g
  have hind : d.Indep w Ψ := KFock.away_inv R w Ψ hΨ
  obtain ⟨A, hA⟩ := hAw F E σ d R w x hx
  obtain ⟨-, hAT⟩ := hA Ψ hind
  refine ⟨y₀, A Ψ, ?_, ?_⟩
  · intro Φ hΦ f hf hT' y
    have h1 := (hL (y₀ * y) f hf).2 Ψ hind Φ hΦ hT'
    have hmem : d.om (R.ι w (y₀ * y)) Φ ∈ d.sch := om_mem d _ hΦ
    have h2 := hAT (L (y₀ * y) f) (hL (y₀ * y) f hf).1 _ hmem h1
    rw [hg, mul_assoc, ← map_mul (R.ι w), map_mul d.om, Module.End.mul_apply]
    exact h2
  · intro δ hδ
    obtain ⟨hTs, hTsurj, -⟩ := hT.1 F E σ d
    have hm := KFock.tens_mem d R w _ (isSw_gauss hδ) Ψ hΨ
    obtain ⟨Φ, hΦ, hTΦ⟩ := hTsurj _ hm
    have h2 := hAT _ (isSw_gauss hδ) Φ hΦ hTΦ
    rw [← h2]
    exact hTs _ (om_mem d x hΦ)
end PositivityTheory.SiegelWeilFormula.Kdil
