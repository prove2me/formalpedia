-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:35.941152+00:00
-- url     : https://prove2.me/submissions/c881155c-5f74-4e25-8f44-50eb8a0eeca1

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_de.hex_65.Thm_GlobalTheory_Dict_Poisson_ctr_nat
import Theorems.hex_78.hex_6e.Thm_GlobalTheory_Dict_Poisson_ctr_smul
import Theorems.hex_c7.hex_7c.Thm_GlobalTheory_Dict_Poisson_ctr_rows
import Theorems.hex_fc.hex_ba.Thm_GlobalTheory_Dict_Poisson_row_mem
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_88.hex_78.Thm_GlobalTheory_SW_TensLat_mem_tens_iff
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat GlobalTheory.SW.Base
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {M N s : ℕ} {Λ : Lt E n} {L : Lt E r} {P Q : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (hΛ : Λ ∈ Vset E n M) (hM : 1 < M) (hMQ : (M : 𝓞 E) ∈ Q)
    {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ (idq P Q L)) :
    ∃ y' : Matrix (Fin n) (Fin r) E, (∀ k, (M : E) • y' k ∈ P • L) ∧
      ∀ Y ∈ tens Λ (idq P Q L), (∀ k, Y k - y' k ∈ L) → y - Y ∈ tens Λ L := by
  obtain ⟨s, -, hsM, hs, hs'⟩ := hΛ.2.2
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hsM
  have hab' : (a : E) * s + b * M = 1 := by exact_mod_cast hab
  have hsub : ∀ (A A' : Matrix (Fin n) (Fin r) E) (w : Fin n → E),
      ctr (A - A') w = ctr A w - ctr A' w := by
    intro A A' w
    unfold ctr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub]
    rfl
  have hcast : ∀ x : Fin r → E, (M : E) • x = (M : 𝓞 E) • x := fun x => by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hML : ∀ x ∈ idq P Q L, (M : E) • x ∈ L := fun x hx => by
    have h : (M : 𝓞 E) • x ∈ P • L := hx _ hMQ
    rw [hcast]
    exact Submodule.smul_le_right h
  refine ⟨((a : E) * s) • y, fun k => ?_, fun Y hY hYk => ?_⟩
  · have h1 : (s : E) • y k ∈ idq P Q L := row_mem hΛ hs' hy k
    have h2 : (M : 𝓞 E) • ((s : E) • y k) ∈ P • L := h1 _ hMQ
    have e : (M : E) • (((a : E) * s) • y) k = a • ((M : 𝓞 E) • ((s : E) • y k)) := by
      rw [← hcast, ← Int.cast_smul_eq_zsmul E]
      show (M : E) • (((a : E) * s) • y k) = (a : E) • ((M : E) • ((s : E) • y k))
      simp only [smul_smul]
      congr 1
      ring
    rw [e]
    exact zsmul_mem h2 a
  · rw [mem_tens_iff hΛ]
    intro w hw
    have hx : ctr (y - Y) w ∈ idq P Q L := (mem_tens_iff hΛ _ _).1 (sub_mem hy hY) w hw
    have hy' : ctr y w ∈ idq P Q L := (mem_tens_iff hΛ _ _).1 hy w hw
    have hD : ∀ k, (Y - ((a : E) * s) • y) k ∈ L := fun k => hYk k
    have hsx : (s : E) • ctr (y - Y) w ∈ L := by
      have e : y - Y = ((b : E) * M) • y - (Y - ((a : E) * s) • y) := by
        have h0 : ((b : E) * M) • y + ((a : E) * s) • y = y := by
          rw [← add_smul, show (b : E) * M + a * s = 1 by linear_combination hab', one_smul]
        calc y - Y = (((b : E) * M) • y + ((a : E) * s) • y) - Y := by rw [h0]
          _ = _ := by abel
      rw [← ctr_nat, e, hsub, ctr_nat, ctr_smul]
      refine sub_mem ?_ (ctr_rows hD (hs w hw))
      have e3 : (s : E) • (((b : E) * M) • ctr y w) = ((s * b : ℤ) : E) • ((M : E) • ctr y w) := by
        simp only [smul_smul]
        congr 1
        push_cast
        ring
      rw [e3, Int.cast_smul_eq_zsmul]
      exact zsmul_mem (hML _ hy') _
    have e4 : ctr (y - Y) w = a • ((s : E) • ctr (y - Y) w) + b • ((M : E) • ctr (y - Y) w) := by
      rw [← Int.cast_smul_eq_zsmul E, ← Int.cast_smul_eq_zsmul E, smul_smul, smul_smul, ← add_smul,
        hab', one_smul]
    rw [e4]
    exact add_mem (zsmul_mem hsx a) (zsmul_mem (hML _ hx) b)
end GlobalTheory.Dict.Poisson
