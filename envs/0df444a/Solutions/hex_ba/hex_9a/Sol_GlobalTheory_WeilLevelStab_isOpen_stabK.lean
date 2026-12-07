-- Prove2me | solution 1 for GlobalTheory.WeilLevelStab.isOpen_stabK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:27:45.521192+00:00
-- url     : https://prove2.me/submissions/91b21233-42f9-48ba-a7ac-d1e660c1a17f

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_02.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeLevelOpenStabilizerUnitary
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_ba.hex_6f.Thm_GlobalTheory_Mem_CoefInv_eventually_mod
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField IsDedekindDomain Matrix
open scoped Topology
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.WeilLevelStab
open GlobalTheory.SplitScalar GlobalTheory.HeisOrtho GlobalTheory.Mem.CoefInv
variable {D : D7}
namespace GlobalTheory.WeilLevelStab
theorem _root_.solution (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (c : ℕ) (hc : 0 < c) :
    IsOpen ((stabK S T (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
      fun _ => True) c : Subgroup (GA D T)) : Set (GA D T)) := by
  have h := eventually_mod ΛS ΛT hS hT c hc
  have ht : Filter.Tendsto (fun k : GA D T => ((1 : GA D S), k)) (𝓝 1) (𝓝 1) := by
    have := ((continuous_const (y := (1 : GA D S))).prodMk continuous_id).tendsto (1 : GA D T)
    exact this
  have ti : Filter.Tendsto (fun k : GA D T => k⁻¹) (𝓝 1) (𝓝 1) := by
    have := (continuous_inv (G := GA D T)).tendsto 1
    rwa [inv_one] at this
  have h1 := ht.eventually h
  have h2 := ti.eventually h1
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [h1, h2] with k hk hk'
  exact ⟨hk, hk'⟩
end GlobalTheory.WeilLevelStab
