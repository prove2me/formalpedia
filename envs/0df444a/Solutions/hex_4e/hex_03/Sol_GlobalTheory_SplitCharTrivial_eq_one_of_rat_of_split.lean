-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.eq_one_of_rat_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:30.885086+00:00
-- url     : https://prove2.me/submissions/0ab7da92-1ca8-4422-babc-dda588ceaca8

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_f4.hex_2f.Thm_GlobalTheory_SplitCharTrivial_eq_one_inf
import Theorems.hex_b2.hex_81.Thm_GlobalTheory_SplitCharTrivial_tendsto_one_of_finCong
import Theorems.hex_25.hex_72.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_suppSplit
import Theorems.hex_77.hex_83.Thm_GlobalTheory_UnRep_Space_exists_rep_suppSplit
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_UnRep_exists_rep_suppSplit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (ν : GA D V →* Circle), Continuous ν → (∀ γ ∈ GQ V, ν γ = 1) → (∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1) → ∀ g, ν g = 1 := by
  intro D V ν hν hq hs g
  choose γ hγ a ha h hh k hk e hc hsp using
    fun n : ℕ => GlobalTheory.UnRep.Space.exists_rep_suppSplit D V n.factorial n.factorial_pos g
  have h1 : ∀ n, ν g = ν (k n) := fun n => by
    rw [e n, map_mul, map_mul, map_mul, hq _ (hγ n), eq_one_inf hν hq hs _ (ha n),
      eq_one_of_suppSplit hs (hh n) (hsp n), one_mul, one_mul, one_mul]
  have t := (hν.tendsto _).comp (tendsto_one_of_finCong hk hc)
  rw [map_one] at t
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h1) t
end GlobalTheory.SplitCharTrivial
