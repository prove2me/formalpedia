-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.fin_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:41.356142+00:00
-- url     : https://prove2.me/submissions/8dd230a7-a864-4e6c-8c1b-964632cc4f79

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_4a.hex_90.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_fin_gen
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_08.hex_34.Thm_GlobalTheory_AfTensNbhd_exists_clopen_compact_nbhd_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem _root_.solution (D : D7) (a b c : ℕ) (ι : Fin c → Fin b)
    (g : (Fin a → Fin b → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ)
    (hg : g ∈ WeilM.SB (Fin a → Fin b → Af D.host.F ⊗[D.host.F] D.host.E)) :
    ∃ G ∈ WeilM.SB (Fin a → Fin c → Af D.host.F ⊗[D.host.F] D.host.E),
      (∀ y, 0 ≤ (G y).re ∧ (G y).im = 0) ∧ ∀ x, ‖g x‖ ≤ (G fun i j => x i (ι j)).re := by
  haveI : IsModuleTopology (Af D.host.F) (Af D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
  haveI h1 : IsTopologicalAddGroup (Af D.host.F ⊗[D.host.F] D.host.E) :=
    IsModuleTopology.topologicalAddGroup (Af D.host.F) _
  haveI h2 : IsTopologicalAddGroup (Fin c → Af D.host.F ⊗[D.host.F] D.host.E) := Pi.topologicalAddGroup
  haveI h3 : IsTopologicalAddGroup (Fin a → Fin c → Af D.host.F ⊗[D.host.F] D.host.E) := Pi.topologicalAddGroup
  obtain ⟨U, hUc, hUk, h0⟩ := GlobalTheory.AfTensNbhd.exists_clopen_compact_nbhd_zero D a c
  exact fin_gen (fun x i j => x i (ι j))
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply (ι j)).comp (continuous_apply i))
    U hUc hUk h0 g hg
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
