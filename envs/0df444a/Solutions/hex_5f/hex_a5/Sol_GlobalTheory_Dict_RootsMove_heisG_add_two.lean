-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.heisG_add_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:32:13.649101+00:00
-- url     : https://prove2.me/submissions/bd15bd76-7b9e-404e-b9e5-b0042717fdfa

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates
import Theorems.hex_2b.hex_bc.Thm_GlobalTheory_Dict_RootsMove_heisG_comp
import Theorems.hex_15.hex_21.Thm_GlobalTheory_Dict_RootsMove_sumEF_smul
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (hs : IsSympl X bas) (hL : SelfD X L) {M : ℕ}
    {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {w : E} (hw : IsIntegral ℤ w) {u : TF n g}
    (hu : IsVac X bas w (tens Λ L) u) (y : Matrix (Fin n) (Fin r) E) {d : Matrix (Fin n) (Fin r) E}
    (hd : d ∈ tens Λ L) {c : ℤ} (hc : ∑ k, EF X (y k) (d k) = c) :
    heisG X bas (y + ((2 : ℕ) : E) • d) u = heisG X bas y u := by
  obtain ⟨hsb, -, hfix⟩ := hu
  have h2d : ((2 : ℕ) : E) • d ∈ tens Λ L := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem _ hd 2
  obtain ⟨m, hm⟩ := (TensLat.tens_selfDual hΛ hL d).mp hd (w • d) (TensLat.smul_mem_tens hΛ hw hd)
  have heps : epsW X w (((2 : ℕ) : E) • d) = 1 := by
    unfold epsW
    have hsum : ∑ k, EF X ((((2 : ℕ) : E) • d) k) (w • (((2 : ℕ) : E) • d) k) =
        ∑ k, EF X ((((2 : ℕ) : E) • d) k) ((((2 : ℕ) : E) • (w • d)) k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      show w • ((2 : ℕ) : E) • d k = ((2 : ℕ) : E) • w • d k
      exact smul_comm _ _ _
    have hq : ∑ k, EF X ((((2 : ℕ) : E) • d) k) ((((2 : ℕ) : E) • (w • d)) k) = ((4 * m : ℤ) : ℚ) := by
      rw [sumEF_smul, hm]
      push_cast
      ring
    rw [hsum, hq]
    have e : (Real.pi : ℂ) * I * (((4 * m : ℤ) : ℚ) : ℂ) = ((2 * m : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have h2fix : heisG X bas (((2 : ℕ) : E) • d) u = u := by
    have := hfix _ h2d
    rwa [heps, one_smul] at this
  have h1 := sumEF_smul (X := X) 1 2 y d
  simp only [Nat.cast_one, one_smul] at h1
  have hexp : cexp (-(Real.pi * I * ((∑ k, EF X (y k) ((((2 : ℕ) : E) • d) k) : ℚ) : ℂ))) = 1 := by
    have hq : ∑ k, EF X (y k) ((((2 : ℕ) : E) • d) k) = ((2 * c : ℤ) : ℚ) := by
      rw [h1, hc]
      push_cast
      ring
    rw [hq]
    have e : -((Real.pi : ℂ) * I * (((2 * c : ℤ) : ℚ) : ℂ)) = ((-c : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hcomp := heisG_comp hs y (((2 : ℕ) : E) • d) hsb
  rw [h2fix, hexp, one_smul] at hcomp
  exact hcomp.symm
end GlobalTheory.Dict.RootsMove
