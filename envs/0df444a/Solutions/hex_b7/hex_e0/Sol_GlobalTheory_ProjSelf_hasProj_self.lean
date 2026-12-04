-- Prove2me | solution 1 for GlobalTheory.ProjSelf.hasProj_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:35.090255+00:00
-- url     : https://prove2.me/submissions/5b6edb77-0693-4b87-be2a-bc6d84a9565f

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsGaugeAdjointIntegralEndPairAddStatement
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeAdjointEndPairElementaryBlockStatement
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LimitIdempotentRangeLeSumEigenspacesStatement
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlace
import Theorems.hex_ab.hex_8e.Thm_GlobalTheory_ProjSelf_blks_mulVec
import Theorems.hex_a4.hex_c0.Thm_GlobalTheory_ProjSelf_isEnd_blks
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_ProjSelf_exists_pair
import Theorems.hex_8b.hex_15.Thm_GlobalTheory_ProjSelf_hasProj_of
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_27.hex_dd.Thm_GlobalTheory_ActionLimit_Low_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ProjSelf
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.ProjSelf
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0), HasProj (Y.rawSelf p) V := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p
  obtain ⟨b, hb⟩ := exists_pair Y p
  have hgi : ∀ a r s, V.Ge 0 (p.gm a r s) := by
    intro a r s
    obtain ⟨G, hG⟩ := p.gm_lim 0
    have := (hG a r s).add (by simpa using p.em_int a (G r s))
    simpa using this
  have hφ : ∀ r s : Fin 2, ∀ N : ℕ, ∃ x : O, ∀ a, V.Ge N (p.gm a r 0 * p.gm (a + p.hd) s 1 - p.em a x) := by
    intro r s N
    obtain ⟨G, hG⟩ := p.gm_lim N
    refine ⟨G r 0 * star (G s 1), fun a => ?_⟩
    have := ((hgi a r 0).mul_int (hG (a + p.hd) s 1)).add
      ((p.em_int (a + p.hd) (G s 1)).mul_int (hG a r 0))
    convert this using 1
    rw [map_mul, p.em_conj]
    ring
  choose M M' e1 e2 hM hM' hv hv' using fun r s : Fin 2 =>
    hb (fun a => p.gm a r 0 * p.gm (a + p.hd) s 1) (hφ r s)
  have hu : ∀ g c x, (Y.rawSelf p).u g c x = p.gm (p.ty0 c) x.1 g * p.e c x.2 := fun _ _ _ => rfl
  have hcol : ∀ g c s, (fun j => (Y.rawSelf p).u g c (s, j)) = p.gm (p.ty0 c) s g • p.e c := fun _ _ _ => rfl
  have k0 : ∀ g c, (blks M).mulVec ((Y.rawSelf p).u g c) = (if 1 = g then (0 : C) else 1) • (Y.rawSelf p).u 0 c := by
    intro g c
    funext x
    rw [blks_mulVec, ← p.gm_hyp (p.ty0 c) 1 g, Pi.smul_apply, hu, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcol, Matrix.mulVec_smul, hM]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have k1 : ∀ g c, (blks fun s r => M' r s).mulVec ((Y.rawSelf p).u g c) =
      (if 0 = g then (0 : C) else 1) • (Y.rawSelf p).u 1 c := by
    intro g c
    funext x
    rw [blks_mulVec, ← p.gm_hyp (p.ty0 c) 0 g, Pi.smul_apply, hu, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcol, Matrix.mulVec_smul, hM', add_assoc, p.hd_two, add_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have i1 : IsEnd (Y.rawSelf p) V (blks M) (blks fun s r => M' r s) :=
    isEnd_blks Y p M (fun s r => M' r s) e1
  have i2 : IsEnd (Y.rawSelf p) V (blks fun s r => M' r s) (blks M) :=
    isEnd_blks Y p (fun s r => M' r s) M fun r s => e2 s r
  refine hasProj_of _ _ _ i1 i2 (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) ?_ ?_
  · rw [k0, if_neg (by decide), one_smul]
  · rw [k1, if_neg (by decide), one_smul]
  · rw [k0, if_pos rfl, zero_smul]
  · rw [k1, if_pos rfl, zero_smul]
  · intro v
    refine ⟨fun c => ∑ s, b (fun j => v (s, j)) c * p.gm (p.ty0 c + p.hd) s 1, ?_⟩
    funext x
    show (blks M).mulVec v x = (∑ c, (∑ s, b (fun j => v (s, j)) c * p.gm (p.ty0 c + p.hd) s 1) •
      (Y.rawSelf p).u 0 c) x
    rw [blks_mulVec, Finset.sum_apply]
    simp only [Pi.smul_apply, hu, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mulVec_smul, hM]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro v
    refine ⟨fun c => ∑ s, b (fun j => v (s, j)) c * p.gm (p.ty0 c + p.hd) s 0, ?_⟩
    funext x
    show (blks fun s r => M' r s).mulVec v x = (∑ c, (∑ s, b (fun j => v (s, j)) c * p.gm (p.ty0 c + p.hd) s 0) •
      (Y.rawSelf p).u 1 c) x
    rw [blks_mulVec, Finset.sum_apply]
    simp only [Pi.smul_apply, hu, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv', Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mulVec_smul, hM', add_assoc, p.hd_two, add_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end GlobalTheory.ProjSelf
