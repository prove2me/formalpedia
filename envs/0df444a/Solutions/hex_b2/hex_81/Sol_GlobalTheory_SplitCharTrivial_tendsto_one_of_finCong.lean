-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.tendsto_one_of_finCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:04:11.035152+00:00
-- url     : https://prove2.me/submissions/9c209cf6-c096-4e31-96fc-5f540f54f400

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
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_41.hex_1e.Thm_GlobalTheory_SplitCharTrivial_tendsto_AE
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_SplitRepsOpen_tendsto_one_of_cong
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {V : HSp D} {ν : GA D V →* Circle}
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution {k : ℕ → GA D V} (hk : ∀ n, k n ∈ GfC V) (hc : ∀ n, FinCong V n.factorial (k n)) :
    Tendsto k atTop (𝓝 1) := by
  obtain ⟨h1, -, h3, h4, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  have key : ∀ u : ℕ → GA D V, (∀ n, u n ∈ GfC V) → (∀ n : ℕ, FinCong V n.factorial (u n)) →
      Tendsto (fun n => Formalism.L2.Theta.mt V (u n)) atTop (𝓝 (Formalism.L2.Theta.mt V 1)) := fun u hu hu' => by
    have t : Tendsto (fun n => (finHom V (u n)).1) atTop (𝓝 (finHom V 1).1) := by
      rw [map_one]
      refine GlobalTheory.SplitRepsOpen.tendsto_one_of_cong D.host.F D.host.E _ h3 h4 _ fun n => ?_
      have := hu' n
      unfold GlobalTheory.Member.FinCong at this
      rw [h1] at this
      exact this
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_AE ?_
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
    refine tendsto_const_nhds.congr fun n => ?_
    change (infHom V 1).1 i j = (infHom V (u n)).1 i j
    rw [map_one, show infHom V (u n) = 1 from hu n]
  exact tendsto_UJ (cA D) (JR (AF D.host.F) V.gram) (key k hk hc)
    ((key (fun n => (k n)⁻¹) (fun n => inv_mem (hk n))
      fun n => GlobalTheory.Member.PrincLevel.finCong_inv (hc n)).trans (by rw [← inv_one]; exact le_rfl))
end GlobalTheory.SplitCharTrivial
