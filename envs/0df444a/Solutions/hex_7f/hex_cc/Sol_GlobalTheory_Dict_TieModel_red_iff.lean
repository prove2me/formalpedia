-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.red_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:56.577715+00:00
-- url     : https://prove2.me/submissions/1714b244-7f54-4172-b0cd-f843e6c3b563

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_1f.hex_91.Thm_GlobalTheory_Dict_TieModel_cong_mono
import Theorems.hex_fc.hex_c7.Thm_GlobalTheory_Dict_TieModel_coeff_cong_factor
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_Dict_TieModel_exists_cong
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_91.hex_16.Thm_GlobalTheory_SW_Lev_cong_of_red
import Theorems.hex_a5.hex_cc.Thm_GlobalTheory_SW_Lev_cong_sum
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_be.hex_30.Thm_GlobalTheory_SW_Lev_cop_glue
import Theorems.hex_37.hex_12.Thm_GlobalTheory_SW_Lev_cop_of_sub_one
import Theorems.hex_35.hex_f7.Thm_GlobalTheory_SW_Lev_exists_lift
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_SW_Lev_loc_mono
import Theorems.hex_2e.hex_c0.Thm_GlobalTheory_SW_Lev_red_comb
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_SW_Lev_red_one
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution (D : SW.Level X) {𝔞 𝔟 : Ideal (𝓞 E)} (hm : D.𝔪 = 𝔞 * 𝔟) (hc : IsCoprime 𝔞 𝔟)
    {L : Lt E r} (hL : L ∈ D.lats) {y z : Fin r → Fin r → E} (hz : ∀ i, z i ∈ L)
    (h1 : ∀ i, Cong X 𝔟 (y i) (z i)) (h2 : ∀ i, Cong X 𝔞 (y i) (D.β i)) :
    (∃ k : GL (Fin r) (𝓞 E ⧸ D.𝔪), (∀ i j, ∃ a ∈ 𝔞,
      (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j =
        Ideal.Quotient.mk D.𝔪 a) ∧ D.Red y k) ↔
    L ≤ loc 𝔟 (Submodule.span (𝓞 E) (Set.range z) ⊔ 𝔟 • L) := by
  obtain ⟨-, s, hs, hLΛ, hΛL⟩ := hL
  have ha : D.𝔪 ≤ 𝔞 := hm.le.trans Ideal.mul_le_left
  have hb : D.𝔪 ≤ 𝔟 := hm.le.trans Ideal.mul_le_right
  have hsb : IsCoprime (Ideal.span {s}) 𝔟 := (hm ▸ hs.of_mul_right_left).of_mul_right_right
  have l1 : loc 𝔟 (𝔟 • X.Λ) ≤ loc 𝔟 (𝔟 • L) := fun v ⟨t, ht, hv⟩ =>
    loc_loc ht ⟨s, hsb, smul_map_mem LinearMap.id hΛL hv⟩
  have l2 : 𝔟 • L ≤ loc 𝔟 (𝔟 • X.Λ) := fun v hv => ⟨s, hsb, smul_map_mem LinearMap.id hLΛ hv⟩
  constructor
  · rintro ⟨k, -, hk⟩ v hv
    obtain ⟨b, hb'⟩ := exists_lift k⁻¹
    have h3 := red_comb hk hb'
    rw [mul_inv_cancel] at h3
    refine loc_loc hsb (SetLike.le_def.1 (D.β_span.trans (sup_le (Submodule.span_le.2 ?_) ?_)) (hLΛ v hv))
    · rintro _ ⟨i, rfl⟩
      have h4 := cong_trans (cong_mono hb (cong_of_red red_one h3 i)) (cong_sum h1 fun j => b j i)
      have := add_mem (loc_mono (le_sup_right (a := Submodule.span (𝓞 E) (Set.range z))) (l1 (cong_iff.1 h4)))
        (le_loc _ (Submodule.mem_sup_left (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
          Submodule.smul_mem _ (b j i) (Submodule.subset_span ⟨j, rfl⟩))))
      rwa [sub_add_cancel] at this
    · exact (Submodule.smul_mono hb le_rfl).trans ((le_loc _).trans (l1.trans (loc_mono le_sup_right)))
  · intro h
    have hy (i) : y i ∈ loc D.𝔪 X.Λ := by
      have a1 : y i ∈ loc 𝔞 X.Λ := by
        simpa using add_mem (loc_mono Submodule.smul_le_right (cong_iff.1 (h2 i))) (le_loc _ (D.β_mem i))
      have a2 : y i ∈ loc 𝔟 X.Λ := by
        simpa using add_mem (loc_mono Submodule.smul_le_right (cong_iff.1 (h1 i)))
          (show z i ∈ loc 𝔟 X.Λ from ⟨s, hsb, hLΛ _ (hz i)⟩)
      obtain ⟨t, ht, a1⟩ := a1
      obtain ⟨t', ht', a2⟩ := a2
      obtain ⟨p, q, hpq⟩ := cop_glue hc ht ht'
      refine ⟨_, hm ▸ hpq, ?_⟩
      rw [add_smul, mul_smul, mul_smul]
      exact add_mem (X.Λ.smul_mem _ a1) (X.Λ.smul_mem _ a2)
    have hk (i) : ∃ c : Fin r → 𝓞 E, Cong X D.𝔪 (y i) (∑ j, c j • D.β j) := by
      obtain ⟨u, hu, e⟩ := exists_cong (N := Submodule.span (𝓞 E) (Set.range D.β)) (hy i)
        (loc_mono (D.β_span.trans (sup_le_sup_left (le_loc _) _)) (hy i))
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
      exact ⟨c, e⟩
    have hb' (i) : ∃ c : Fin r → 𝓞 E, Cong X 𝔟 (D.β i) (∑ j, c j • z j) := by
      obtain ⟨u, hu, e⟩ := exists_cong (N := Submodule.span (𝓞 E) (Set.range z)) (le_loc _ (D.β_mem i))
        (loc_loc hsb (loc_mono (sup_le_sup_left l2 _) (h (hΛL _ (D.β_mem i)))))
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
      exact ⟨c, e⟩
    choose k hk using hk
    choose b hb' using hb'
    let K : Matrix (Fin r) (Fin r) (𝓞 E) := Matrix.of fun j i => k i j
    let B : Matrix (Fin r) (Fin r) (𝓞 E) := Matrix.of fun j i => b i j
    have one (i) : D.β i = ∑ j, (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i • D.β j := by simp [Matrix.one_apply]
    have e1 (j i) : K j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i ∈ 𝔞 :=
      coeff_cong_factor D (hm.trans (mul_comm _ _)) hc.symm (c := fun j => K j i) (d := fun j => (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i)
        (one i ▸ cong_trans (cong_symm (cong_mono ha (hk i))) (h2 i)) j
    have e2 (j i) : (K * B) j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i ∈ 𝔟 := by
      refine coeff_cong_factor D hm hc (c := fun j => (K * B) j i) (d := fun j => (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i) ?_ j
      rw [← one i]
      have := cong_trans (hb' i) (cong_sum (fun j => cong_trans (cong_symm (h1 j)) (cong_mono hb (hk j))) (b i))
      convert cong_symm this using 1
      simp only [K, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm]
      exact Finset.sum_comm
    have dt {I : Ideal (𝓞 E)} {A : Matrix (Fin r) (Fin r) (𝓞 E)}
        (h : ∀ j i, A j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i ∈ I) : A.det - 1 ∈ I := by
      rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
      have : (Ideal.Quotient.mk I).mapMatrix A = (Ideal.Quotient.mk I).mapMatrix 1 := by
        ext j i; exact Ideal.Quotient.eq.2 (h j i)
      rw [this, map_one, Matrix.det_one]
    have c1 : IsCoprime (Ideal.span {K.det}) 𝔞 := cop_of_sub_one (dt e1)
    have c2 : IsCoprime (Ideal.span {K.det}) 𝔟 := by
      have := cop_of_sub_one (dt e2)
      rw [Matrix.det_mul, ← Ideal.span_singleton_mul_span_singleton] at this
      exact this.of_mul_left_left
    obtain ⟨a, m, hm', e⟩ := cop_iff.1 (hm ▸ c1.mul_right c2 : IsCoprime _ D.𝔪)
    have hu : IsUnit (K.map (Ideal.Quotient.mk D.𝔪)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk D.𝔪), Ideal.Quotient.eq]
      have : K.det * a - 1 = -m := by linear_combination e
      rw [this]; exact neg_mem hm'
    refine ⟨Matrix.GeneralLinearGroup.mk'' _ hu, fun i j => ⟨_, e1 i j, ?_⟩, K, rfl, hk⟩
    rw [map_sub]
    congr 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
end GlobalTheory.Dict.TieModel
