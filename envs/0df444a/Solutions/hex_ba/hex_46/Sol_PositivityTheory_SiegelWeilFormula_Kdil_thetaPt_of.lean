-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.thetaPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:56.391883+00:00
-- url     : https://prove2.me/submissions/f02b0221-b0ff-4f6a-9dfe-02d132d7d366

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
import Definitions.hex_94.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_ThetaPtOf
import Theorems.hex_70.hex_94.Thm_PositivityTheory_SiegelWeilFormula_Kdil_om_mem
import Theorems.hex_de.hex_6f.Thm_PositivityTheory_SiegelWeilFormula_Kdil_S_mem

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
theorem _root_.solution (hT : TAll) : ThetaPt := by
  intro F E _ _ _ _ _ σ d Φ hΦ x h
  obtain ⟨-, hPar, -, hTh, -⟩ := hT
  have hΦ' : d.om x (d.S h Φ) ∈ d.sch := om_mem d x (S_mem d h hΦ)
  rw [← ((hTh F E σ d _ hΦ').1).tsum_eq, (hTh F E σ d Φ hΦ).2 x h]
  refine tsum_congr fun X => ?_
  exact (hPar F E σ d _ (om_mem d x hΦ)).2.2 h _
end PositivityTheory.SiegelWeilFormula.Kdil
