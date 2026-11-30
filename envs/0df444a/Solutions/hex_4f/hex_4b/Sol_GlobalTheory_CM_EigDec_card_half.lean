-- Prove2me | solution 1 for GlobalTheory.CM.EigDec.card_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:59:41.352062+00:00
-- url     : https://prove2.me/submissions/29b7565d-7fc7-447c-b2f3-e7f97b413bfe

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Theorems.hex_66.hex_34.Thm_GlobalTheory_CM_EigDec_bar_rt
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.EigDec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.CM.EigDec
theorem _root_.solution {K : Type} [Field K] [NumberField K] {ρ : 𝓞 K} (hs : Splits E K) (hρ : ρ ^ 2 = -(H.d : 𝓞 K)) :
    (∀ τ : 𝓞 E →+* 𝓞 K, ¬ τ H.rt = ρ ↔ τ H.rt = -ρ) ∧
    Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = ρ} = Module.finrank ℚ E / 2 ∧
    Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = -ρ} = Module.finrank ℚ E / 2 := by
  have hd0 : (H.d : 𝓞 K) ≠ 0 := by exact_mod_cast H.d_prime.ne_zero
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    apply hd0
    simpa using hρ.symm
  have hne : ρ ≠ -ρ := by
    intro h
    apply hρ0
    have h2 : (2 : 𝓞 K) * ρ = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 two_ne_zero
    · exact h3
  have key : ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ ∨ τ H.rt = -ρ := by
    intro τ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, H.rt_sq, hρ]
    simp
  have part1 : ∀ τ : 𝓞 E →+* 𝓞 K, ¬ τ H.rt = ρ ↔ τ H.rt = -ρ := by
    intro τ
    constructor
    · intro h
      exact (key τ).resolve_left h
    · intro h h'
      exact hne (h'.symm.trans h)
  have hbar : H.bar H.rt = -H.rt := bar_rt H
  let e : {τ : 𝓞 E →+* 𝓞 K // τ H.rt = ρ} ≃ {τ : 𝓞 E →+* 𝓞 K // τ H.rt = -ρ} :=
    { toFun := fun τ => ⟨τ.1.comp H.bar.toRingHom, by simp [hbar, τ.2]⟩
      invFun := fun τ => ⟨τ.1.comp H.bar.toRingHom, by simp [hbar, τ.2]⟩
      left_inv := fun τ => by
        apply Subtype.ext
        apply RingHom.ext
        intro a
        simp
      right_inv := fun τ => by
        apply Subtype.ext
        apply RingHom.ext
        intro a
        simp }
  have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hfin : Finite (𝓞 E →+* 𝓞 K) := Nat.finite_of_card_ne_zero (by rw [hs]; omega)
  classical
  have hsum : Nat.card (𝓞 E →+* 𝓞 K) =
      Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = ρ} + Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = -ρ} := by
    rw [← Nat.card_congr (Equiv.sumCompl fun τ : 𝓞 E →+* 𝓞 K => τ H.rt = ρ), Nat.card_sum]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight part1)
  have heq : Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = ρ} = Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = -ρ} :=
    Nat.card_congr e
  rw [hs] at hsum
  refine ⟨part1, ?_, ?_⟩ <;> omega
end GlobalTheory.CM.EigDec
