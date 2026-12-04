-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.isUnit_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:30:00.788088+00:00
-- url     : https://prove2.me/submissions/84d162a9-d609-406b-870d-3f2813888407

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_18.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IsUnitOfComp
import Theorems.hex_d4.hex_80.Thm_PositivityTheory_Rg_Rsw_L_LGenK_ext_comp
import Theorems.hex_a5.hex_14.Thm_PositivityTheory_Rg_Rsw_L_LGenK_glue_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution (D : D7) (y : AE D) (hf : ∀ v, ∃ z ∈ intLoc D.host.F D.host.E v, cv D v y * z = 1)
    (hi : infPart D y = 1) : IsUnit y := by
  choose z hz hzy using hf
  obtain ⟨s, hs, hs0⟩ := glue_one D z hz
  set e : AE D := pairA D.host.F 1 0 ⊗ₜ[D.host.F] (1 : D.host.E) with he
  have hev : ∀ v, cv D v e = 0 := by
    intro v
    show (evFin D.host.F v (pairA D.host.F 1 0)) ⊗ₜ[D.host.F] (1 : D.host.E) = 0
    have : evFin D.host.F v (pairA D.host.F 1 0) = 0 := rfl
    rw [this, TensorProduct.zero_tmul]
  have hei : infPart D e = 1 := rfl
  have h1 : y * (s + e) = 1 := by
    refine ext_comp (fun v => ?_) ?_
    · rw [map_mul, map_add, hs, hev, add_zero, hzy, map_one]
    · rw [map_mul, map_add, hs0, hei, zero_add, hi, mul_one, map_one]
  exact ⟨⟨y, s + e, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
end PositivityTheory.Rg.Rsw.L.LGenK
