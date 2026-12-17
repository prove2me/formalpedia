-- Prove2me | solution 1 for GlobalTheory.ArLieBase.PresAll.norm_natCast_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:07:12.215482+00:00
-- url     : https://prove2.me/submissions/1f78f293-23d6-4ed1-be07-08d1660f7345

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_d8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_norm_p
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_PadicComplexHost_norm_p
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.PresAll
namespace GlobalTheory.ArLieBase.PresAll
theorem _root_.solution (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : Nat.Coprime m p) : ‖(m : ℂ_[p])‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one _ m) ?_
  have hpn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [PadicComplexHost.norm_p p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 : ((m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hm]; rfl
  have h2 : (m : ℂ_[p]) * (Nat.gcdA m p : ℂ_[p]) + (p : ℂ_[p]) * (Nat.gcdB m p : ℂ_[p]) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ_[p]) h1
  have ha := IsUltrametricDist.norm_intCast_le_one ℂ_[p] (Nat.gcdA m p)
  have hb := IsUltrametricDist.norm_intCast_le_one ℂ_[p] (Nat.gcdB m p)
  have h3 : (1 : ℝ) ≤ max ‖(m : ℂ_[p]) * (Nat.gcdA m p : ℂ_[p])‖ ‖(p : ℂ_[p]) * (Nat.gcdB m p : ℂ_[p])‖ := by
    have := IsUltrametricDist.norm_add_le_max ((m : ℂ_[p]) * (Nat.gcdA m p : ℂ_[p])) ((p : ℂ_[p]) * (Nat.gcdB m p : ℂ_[p]))
    rwa [h2, norm_one] at this
  have h4 : ‖(p : ℂ_[p]) * (Nat.gcdB m p : ℂ_[p])‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖(Nat.gcdB m p : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 := by gcongr
      _ < 1 := by rwa [_root_.mul_one]
  have h5 : 1 ≤ ‖(m : ℂ_[p]) * (Nat.gcdA m p : ℂ_[p])‖ := by
    rcases le_max_iff.1 h3 with h | h
    · exact h
    · exact absurd h (not_le.2 h4)
  rw [norm_mul] at h5
  nlinarith [norm_nonneg (m : ℂ_[p]), norm_nonneg (Nat.gcdA m p : ℂ_[p])]
end GlobalTheory.ArLieBase.PresAll
