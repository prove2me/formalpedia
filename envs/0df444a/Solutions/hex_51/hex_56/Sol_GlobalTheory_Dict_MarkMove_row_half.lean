-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.row_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:12.373561+00:00
-- url     : https://prove2.me/submissions/bc0e4847-aab9-4f9d-aaf8-72fcd3db65ac

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
import Theorems.hex_48.hex_54.Thm_GlobalTheory_Dict_MarkMove_cSep_spec
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_Dict_MarkMove_level_mem
import Theorems.hex_dc.hex_6d.Thm_GlobalTheory_Dict_MarkMove_mem_of_coprime
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_b6.hex_78.Thm_GlobalTheory_SW_Base_mem_of_coprime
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
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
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
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}
namespace GlobalTheory.Dict.MarkMove
theorem _root_.solution (l : Geo.Tor.Level H) {L : Lt E r} {N : ℕ} (hN : l.M ∣ N) {y y' : Fin r → E} (hL : y - y' ∈ L)
    (hy : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • y = (2 * N) • u)
    (hy' : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • y' = (2 * N) • u) :
    ∃ u ∈ Mfr l • L, y = y' + (u + u) ∧ ∃ j : ℕ, ∃ u' ∈ L, l.M ^ j • u = N • u' := by
  obtain ⟨j, hj⟩ := hy
  obtain ⟨j', hj'⟩ := hy'
  set u : Fin r → E := (2⁻¹ : E) • (y - y') with hu
  have huu : u + u = y - y' := by rw [hu, ← add_smul]; norm_num
  have key : ∀ s ∈ l.Mb ^ (j + j'), ∃ u' ∈ L, s • u = N • u' := fun s hs => by
    obtain ⟨a, ha, e⟩ := hj s (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hs)
    obtain ⟨a', ha', e'⟩ := hj' s (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hs)
    refine ⟨a - a', sub_mem ha ha', ?_⟩
    rw [hu, smul_comm, smul_sub, e, e', ← smul_sub, ← Nat.cast_smul_eq_nsmul E, smul_smul,
      ← Nat.cast_smul_eq_nsmul E]
    congr 1
    push_cast
    field_simp
  obtain ⟨u', hu', e⟩ := key _ (Ideal.pow_mem_pow (level_mem l).1 _)
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at e
  have huL : u ∈ L := by
    refine mem_of_coprime L.toAddSubgroup (a := 2) (b := l.M ^ (j + j'))
      (Nat.Coprime.pow_right _ (Nat.coprime_two_left.2 l.odd)) ?_ ?_
    · rw [two_nsmul, huu]; exact hL
    · rw [e]; exact nsmul_mem hu' _
  refine ⟨u, ?_, by rw [huu]; abel, j + j', u', hu', e⟩
  have h1 : 1 - cSep l ∈ l.Mb := by simpa using neg_mem (cSep_spec l).2
  obtain ⟨a, ha, e1⟩ := key _ (Ideal.pow_mem_pow h1 _)
  obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (1 : 𝓞 E) (1 - cSep l) (j + j')
  obtain ⟨k, rfl⟩ := hN
  have : u = (cSep l * t) • u + (l.M : 𝓞 E) • (k • a) := by
    rw [Nat.cast_smul_eq_nsmul, ← mul_smul, ← e1, ← add_smul]
    rw [one_pow, sub_sub_cancel] at ht
    rw [← ht, sub_add_cancel, one_smul]
  rw [this]
  exact add_mem (Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ (cSep_spec l).1) huL)
    (Submodule.smul_mem_smul (level_mem l).2 (nsmul_mem ha k))
end GlobalTheory.Dict.MarkMove
