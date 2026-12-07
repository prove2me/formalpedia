-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LToS.toS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:11.307485+00:00
-- url     : https://prove2.me/submissions/41df9c8d-4289-43aa-a6df-960d92dd4ebe

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_78.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LToSB
import Definitions.hex_71.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_ContinuousHermitianInnerSelf
import Theorems.hex_40.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LToS_isOrb_e
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_60.hex_77.Thm_PositivityTheory_Rg_Rsw_L_LToS_exists_intOff
import Theorems.hex_a0.hex_1c.Thm_PositivityTheory_Rg_Rsw_L_LToS_intOff_adj
import Theorems.hex_b9.hex_8f.Thm_PositivityTheory_Rg_Rsw_L_LToS_intOff_mul
import Theorems.hex_59.hex_98.Thm_PositivityTheory_Rg_Rsw_L_LToS_yv_smul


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
open PositivityTheory.Rg.Rsw.L.LToS
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LToS
variable {D : D7} {a b c r t : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LToS
theorem _root_.solution (hI : IdemEx) : ToS := by
  classical
  intro D r t V b₀ _
  obtain ⟨S₁, h₁⟩ := exists_intOff (rat b₀.1⁻¹ : Mx D r r)
  obtain ⟨S₂, h₂⟩ := exists_intOff (gA V)
  refine ⟨S₁ ∪ S₂, fun S hS e he ν hν => ⟨isOrb_e he ((hI D S).2 e he) hν, fun z hz1 hz2 =>
    ⟨?_, yv_smul ((hI D S).2 e he) V b₀ z⟩⟩⟩
  show IntOff S (mm (rat b₀.1⁻¹) (mm (adj z.1) (mm (gA V) z.2)))
  exact intOff_mul (h₁ S (Finset.union_subset_left hS))
    (intOff_mul (intOff_adj hz1) (intOff_mul (h₂ S (Finset.union_subset_right hS)) hz2))
end PositivityTheory.Rg.Rsw.L.LToS
