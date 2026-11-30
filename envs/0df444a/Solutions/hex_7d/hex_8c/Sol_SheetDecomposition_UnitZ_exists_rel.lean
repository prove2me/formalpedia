-- Prove2me | solution 1 for SheetDecomposition.UnitZ.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:54.670693+00:00
-- url     : https://prove2.me/submissions/317d8729-b960-4bd0-ada0-aa7e1f567432

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
namespace UnitZ
private theorem isIntegral_of_mem_all_valuationSubrings {L : Type} [Field L] (A : Subring L) (x : L)
    (h : ∀ V : ValuationSubring L, A ≤ V.toSubring → x ∈ V) : IsIntegral A x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact isIntegral_zero
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx0
  letI : Invertible x⁻¹ := invertibleOfNonzero hxi
  let B := Algebra.adjoin A {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  by_contra hni
  have hne : Ideal.span {xinv} ≠ ⊤ := by
    intro eq
    apply hni
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top
      (x⁻¹) (⊥ : Ideal A) bot_ne_top (top_unique <| eq.ge.trans le_add_self)
    refine ⟨p, by simpa [Polynomial.Monic, sub_eq_zero] using hp, ?_⟩
    simpa [Polynomial.aeval_def] using hpx
  obtain ⟨V, hAV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  have h1 : x⁻¹ ∈ V.nonunits := hV ⟨xinv, Ideal.subset_span rfl, rfl⟩
  have hBV : A ≤ V.toSubring := fun a ha => hAV (B.algebraMap_mem ⟨a, ha⟩)
  exact ((V.inv_mem_nonunits_iff.mp h1).resolve_left hx0) (h V hBV)
section Div
variable {k : Type} [Field k] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
end Div
section Rep
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ b, Fintype (ι b)]
end Rep
end UnitZ
end SheetDecomposition
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open SheetDecomposition.UnitZ
namespace SheetDecomposition.UnitZ
theorem _root_.solution {S L : Type} [CommRing S] [Field L] (φ : S →+* L) (W : Ideal S) [hW : W.IsPrime]
    (hk : ∀ s, s ∉ W → φ s ≠ 0) (f g : S) (hg : φ g ≠ 0)
    (h : ∀ V : ValuationSubring L, (∀ a, φ a ∈ V) → (∀ s, s ∉ W → (φ s)⁻¹ ∈ V) → φ f / φ g ∈ V) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ s r, s ∉ W ∧ φ (s * (g ^ N * f ^ m)) = φ (r * g ^ m) := by
  classical
  set A := locSub φ W with hA
  have h1W : (1 : S) ∉ W := (Ideal.ne_top_iff_one W).1 hW.ne_top
  have himg : ∀ a, φ a ∈ A := fun a => ⟨a, 1, h1W, by simp⟩
  set x := φ f / φ g with hx
  have hint : IsIntegral A x := isIntegral_of_mem_all_valuationSubrings A x fun V hV =>
    h V (fun a => hV (himg a)) fun s hs => hV ⟨1, s, hs, by rw [map_one]; exact inv_mul_cancel₀ (hk s hs)⟩
  obtain ⟨p, hpm, hpx⟩ := hint
  have hpx' : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  set n := p.natDegree with hn
  have hp1 : p ≠ 1 := by
    rintro rfl
    simp at hpx'
  have key : ∀ m : ℕ, φ g ^ n * x ^ m ∈ A := by
    intro m
    let q : Polynomial A := Polynomial.X ^ m
    have hq := Polynomial.modByMonic_add_div q p
    have hev : x ^ m = Polynomial.aeval x (q %ₘ p) := by
      have := congrArg (Polynomial.aeval x) hq
      simp only [map_add, map_mul, hpx', zero_mul, add_zero] at this
      rw [this]
      simp [q]
    have hdeg : (q %ₘ p).natDegree < n := Polynomial.natDegree_modByMonic_lt _ hpm hp1
    rw [hev, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    have hi' : i < n := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hdeg
    rw [Algebra.smul_def, mul_left_comm]
    refine A.mul_mem (by exact ((q %ₘ p).coeff i).2) ?_
    have hrw : φ g ^ n * x ^ i = φ (g ^ (n - i) * f ^ i) := by
      have hni : n = (n - i) + i := by omega
      rw [map_mul, map_pow, map_pow, hx, div_pow]
      conv_lhs => rw [hni, pow_add]
      field_simp
    rw [hrw]
    exact himg _
  refine ⟨n, fun m => ?_⟩
  obtain ⟨a, s, hs, e⟩ := key m
  refine ⟨s, a, hs, ?_⟩
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ← e, hx, div_pow]
  field_simp
end SheetDecomposition.UnitZ
