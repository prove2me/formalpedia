-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LMuId.intOff_jn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:01.657484+00:00
-- url     : https://prove2.me/submissions/886e2712-0cf2-4e04-8b71-6e275642723e

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_83.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfiniteStatement
import Definitions.hex_d1.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_FromColsSmulApply
import Theorems.hex_dc.hex_fd.Thm_PositivityTheory_Rg_Rsw_L_LMuId_jn_inl
import Theorems.hex_70.hex_9e.Thm_PositivityTheory_Rg_Rsw_L_LMuId_jn_inr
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMuId
variable {D : D7} {a b r t n : ℕ}
theorem solution (S : Finset (Pl D)) (hn : r + t = n) (x : Mx D a r) (v : Mx D a t) :
    IntOff S (jn hn x v) ↔ IntOff S x ∧ IntOff S v := by
  constructor
  · intro h
    refine ⟨fun w hw i k => ?_, fun w hw i k => ?_⟩
    · simpa only [jn_inl] using h w hw i ((finSumFinEquiv.trans (finCongr hn)) (Sum.inl k))
    · simpa only [jn_inr] using h w hw i ((finSumFinEquiv.trans (finCongr hn)) (Sum.inr k))
  · rintro ⟨hx, hv⟩ w hw i j
    obtain ⟨k, rfl⟩ := (finSumFinEquiv.trans (finCongr hn)).surjective j
    rcases k with k | k
    · rw [jn_inl]; exact hx w hw i k
    · rw [jn_inr]; exact hv w hw i k
