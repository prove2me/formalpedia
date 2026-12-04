-- Prove2me | solution 1 for GlobalTheory.SphScalar.spherical_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:21:00.48922+00:00
-- url     : https://prove2.me/submissions/f2c133e0-fc5f-428e-9509-9e4fec18dced

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_98.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTranslatesEqDoubleCosetAverageStatement
import Definitions.hex_a9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelicStatement
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Theorems.hex_94.hex_ba.Thm_GlobalTheory_SphScalar_abs_scalar
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_SphScalar_countRank
import Theorems.hex_fc.hex_ee.Thm_GlobalTheory_SphScalar_rtHom_apply
import Theorems.hex_85.hex_fe.Thm_GlobalTheory_SphScalar_pre_psi
import Theorems.hex_03.hex_85.Thm_GlobalTheory_SphScalar_extendByZeroThroughUnitaryFrame_right_translate
import Theorems.hex_7b.hex_2d.Thm_GlobalTheory_SphScalar_extendByZeroThroughUnitaryFrame_injective
import Theorems.hex_5d.hex_69.Thm_GlobalTheory_SphScalar_extendByZeroThroughUnitaryFrame_hecke
import Theorems.hex_7d.hex_90.Thm_GlobalTheory_SphScalar_opOf_single
import Theorems.hex_5b.hex_01.Thm_GlobalTheory_SphScalar_reps_comap
import Theorems.hex_38.hex_85.Thm_GlobalTheory_SphScalar_sphOp_facts
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_bf.hex_c7.Thm_Formalism_IndefR_principalLevelFrame_heckeG_apply
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_b1.hex_b5.Thm_GlobalTheory_SphLabelOps_Reps_of_dc
import Theorems.hex_79.hex_40.Thm_GlobalTheory_SphLabelOps_exists_hyp
import Theorems.hex_90.hex_ef.Thm_GlobalTheory_SphLabelOps_hyp_eq
import Theorems.hex_be.hex_17.Thm_GlobalTheory_SphLabelOps_label_operators
import Theorems.hex_15.hex_0a.Thm_GlobalTheory_SphLabelOps_opOf_single
import Theorems.hex_95.hex_06.Thm_GlobalTheory_T_sphericalHeckeCombinations_commute_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.SphScalar
open GlobalTheory.SphLabelOps
open GlobalTheory.IdemSupport
namespace GlobalTheory.SphScalar
theorem _root_.solution : ∀ {D : D7} {V : HSp D} {n : ℕ} (hF : D.host.F = maximalRealSubfield D.host.E)
    (Q : principalLevelFrame.RowPsi V n), StdPsi hF Q → ∀ (π : Formalism.L2.NG.FinTyp D.host.E n) Pr d B, SphOp V Pr d B →
      ∃ a : ℂ, ∀ x ∈ π.S, (∀ κ, Q.ψ κ ∈ hyp V Pr → Formalism.L2.NG.rt D.host.E n κ x = x) →
        principalLevelFrame.Hecke₃ Q B x = a • x := by
  intro D V n hF Q _ π Pr d B hB
  classical
  have SG := supported_group_and_prime_idempotents V
  obtain ⟨Kv, hKv⟩ := GlobalTheory.SphLabelOps.exists_hyp V Pr
  obtain ⟨e, f, hef⟩ := SG.2.1 Pr
  obtain ⟨hff, hcf, hfG, -, -⟩ := SG.2.2.1 Pr e f hef
  obtain ⟨-, hsplit, hcomm0⟩ := SG.1 f hff hcf
  have hf0 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hff, sub_self]
  have hKvG : ∀ k ∈ Kv, k ∈ GfC V := fun k hk => by
    have : k ∈ hyp V Pr := by rw [hKv]; exact hk
    exact this.1.1
  have hKvS : ∀ k ∈ Kv, SuppF V f k := fun k hk => by
    have : k ∈ hyp V Pr := by rw [hKv]; exact hk
    rw [GlobalTheory.SphLabelOps.hyp_eq hef] at this
    exact this.2
  have hon : ∀ g ∈ GfC V, ∃ y, Q.ψ y = g := fun g hg => Q.onto g hg
  let K : Subgroup (Formalism.AUTREP.GAf D.host.E n) := Kv.comap Q.ψ
  let Loc : Set (Formalism.AUTREP.GAf D.host.E n) := {h | SuppF V f (Q.ψ h)}
  let Away : Set (Formalism.AUTREP.GAf D.host.E n) := {h | SuppF V (1 - f) (Q.ψ h)}
  have hdec : ∀ g, ∃ a ∈ Loc, ∃ b ∈ Away, g = a * b := by
    intro g
    obtain ⟨g1, g2, h1, h2, hg⟩ := hsplit (Q.ψ g)
    obtain ⟨a, rfl⟩ := hon g1 (hfG g1 h1)
    have hg2 : g2 ∈ GfC V := by
      have : g2 = (Q.ψ a)⁻¹ * Q.ψ g := by rw [hg, inv_mul_cancel_left]
      rw [this]
      exact (GfC V).mul_mem ((GfC V).inv_mem (Q.into a)) (Q.into g)
    obtain ⟨b, rfl⟩ := hon g2 hg2
    exact ⟨a, h1, b, h2, Q.inj (by rw [hg, map_mul])⟩
  have hcomm : ∀ k ∈ K, ∀ b ∈ Away, k * b = b * k := fun k hk b hb =>
    Q.inj (by rw [map_mul, map_mul]; exact (hcomm0 (1 - f) _ _ hf0 (hKvS _ hk) hb).eq)

  have hlab : ∀ a ∈ Loc, ∃ dd, IsLab V Pr dd ∧
      ∀ γ ∈ GlobalTheory.Hk3.rep V Pr dd, ∃ k₁ ∈ hyp V Pr, ∃ k₂ ∈ hyp V Pr, γ = k₁ * Q.ψ a * k₂ := fun a ha => by
    obtain ⟨dd, h1, h2, -⟩ := (GlobalTheory.SphLabelOps.label_operators V Pr).2.2.2.2 e f (Q.ψ a) hef ha
    exact ⟨dd, h1, h2⟩
  choose! dd hdd1 hdd2 using hlab
  have hsph : ∀ a ∈ Loc, SphOp V Pr (dd a) (GlobalTheory.Hk3.rep V Pr (dd a)) := fun a ha => by
    have h := hdd1 a ha
    unfold GlobalTheory.Hk3.rep
    rw [dif_pos h]
    exact h.choose_spec
  have hrepG : ∀ a ∈ Loc, ∀ γ ∈ GlobalTheory.Hk3.rep V Pr (dd a), ∃ y, Q.ψ y = γ := fun a ha γ hγ =>
    hon γ ((sphOp_facts hef hKv (hsph a ha)).1 γ hγ).1
  have hrepsV : ∀ a ∈ Loc, Reps Kv (Q.ψ a) (GlobalTheory.Hk3.rep V Pr (dd a)) := by
    intro a ha
    obtain ⟨-, α, hα⟩ := sphOp_facts hef hKv (hsph a ha)
    obtain ⟨γ0, ⟨hγ0, -⟩, -⟩ := hα.2 α ⟨1, one_mem _, 1, one_mem _, by group⟩
    obtain ⟨k1, hk1, k2, hk2, e1⟩ := hα.1 γ0 hγ0
    obtain ⟨k1', hk1', k2', hk2', e2⟩ := hdd2 a ha γ0 hγ0
    rw [hKv] at hk1' hk2'
    have hαe : α = (k1⁻¹ * k1') * Q.ψ a * (k2' * k2⁻¹) := by
      rw [e1] at e2
      calc α = k1⁻¹ * (k1 * α * k2) * k2⁻¹ := by group
        _ = _ := by rw [e2]; group
    rw [hαe] at hα
    exact Reps.of_dc (mul_mem (inv_mem hk1) hk1') (mul_mem hk2' (inv_mem hk2)) hα
  let R : Formalism.AUTREP.GAf D.host.E n → Finset (Formalism.AUTREP.GAf D.host.E n) :=
    fun a => (GlobalTheory.Hk3.rep V Pr (dd a)).image (principalLevelFrame.pre Q)
  have hR : ∀ a ∈ Loc, Reps K a (R a) := fun a ha =>
    reps_comap Q.ψ Q.inj Kv (fun k hk => hon k (hKvG k hk)) (principalLevelFrame.pre Q) (pre_psi Q) (hrepG a ha) (hrepsV a ha)
  have hsumR : ∀ a ∈ Loc, ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ,
      ∑ γ ∈ R a, rtHom D.host.E n γ x = principalLevelFrame.Hecke₃ Q (GlobalTheory.Hk3.rep V Pr (dd a)) x := by
    intro a ha x
    unfold principalLevelFrame.Hecke₃
    rw [principalLevelFrame.heckeG_apply, Finset.sum_image]
    · rfl
    · intro γ hγ γ' hγ' e
      obtain ⟨y, rfl⟩ := hrepG a ha γ hγ
      obtain ⟨y', rfl⟩ := hrepG a ha γ' hγ'
      rw [pre_psi, pre_psi] at e
      rw [e]

  obtain ⟨hBG, -⟩ := sphOp_facts hef hKv hB
  have hBr : ∀ γ ∈ B, ∃ y, Q.ψ y = γ := fun γ hγ => hon γ (hBG γ hγ).1

  have hfixA : ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ, (∀ k ∈ K, rtHom D.host.E n k x = x) →
      ∀ k ∈ hyp V Pr, rtA V k (ext0 Q x) = ext0 Q x := by
    intro x hx k hk
    have hk' : k ∈ Kv := by rw [hKv] at hk; exact hk
    obtain ⟨κ, rfl⟩ := hon k (hKvG k hk')
    rw [← extendByZeroThroughUnitaryFrame_right_translate]
    exact congrArg _ (hx κ hk')
  have hfixBack : ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ, (∀ k ∈ hyp V Pr, rtA V k (ext0 Q x) = ext0 Q x) →
      ∀ k ∈ K, rtHom D.host.E n k x = x := by
    intro x hx k hk
    apply extendByZeroThroughUnitaryFrame_injective Q
    rw [rtHom_apply, extendByZeroThroughUnitaryFrame_right_translate]
    exact hx _ (by rw [hKv]; exact hk)
  have hBop : ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ, (∀ k ∈ K, rtHom D.host.E n k x = x) →
      ext0 Q (principalLevelFrame.Hecke₃ Q B x) = GlobalTheory.Hk3.opOf (rtA V) Pr (Finsupp.single d 1) (ext0 Q x) := by
    intro x hx
    rw [extendByZeroThroughUnitaryFrame_hecke Q B hBr]
    exact ((GlobalTheory.SphLabelOps.label_operators V Pr).1 d B hB).2 _ (rtA V) _ (hfixA x hx)
  have hRop : ∀ a ∈ Loc, ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ,
      ext0 Q (principalLevelFrame.Hecke₃ Q (GlobalTheory.Hk3.rep V Pr (dd a)) x) =
        GlobalTheory.Hk3.opOf (rtA V) Pr (Finsupp.single (dd a) 1) (ext0 Q x) := by
    intro a ha x
    rw [extendByZeroThroughUnitaryFrame_hecke Q _ (hrepG a ha), opOf_single]
  have hopfix : ∀ c, ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ, (∀ k ∈ K, rtHom D.host.E n k x = x) →
      ∀ k ∈ hyp V Pr, rtA V k (GlobalTheory.Hk3.opOf (rtA V) Pr c (ext0 Q x)) = GlobalTheory.Hk3.opOf (rtA V) Pr c (ext0 Q x) :=
    fun c x hx => (GlobalTheory.SphLabelOps.label_operators V Pr).2.1 c _ (rtA V) _ (hfixA x hx)

  have hTB : ∀ x : Formalism.AUTREP.GAf D.host.E n → ℂ, principalLevelFrame.Hecke₃ Q B x = ∑ γ ∈ B, rtHom D.host.E n (principalLevelFrame.pre Q γ) x := by
    intro x
    unfold principalLevelFrame.Hecke₃
    rw [principalLevelFrame.heckeG_apply]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ x ∈ fixS (rtHom D.host.E n) π.S K, principalLevelFrame.Hecke₃ Q B x = c • x := by
    refine abs_scalar (rtHom D.host.E n) π.S (fun g x hx => π.stable g x hx) π.irr (countRank π)
      K Loc Away hdec hcomm R hR (principalLevelFrame.Hecke₃ Q B) ?_ ?_ ?_
    ·
      intro x hx
      refine ⟨?_, ?_⟩
      · rw [hTB]
        exact π.S.sum_mem fun γ _ => π.stable _ x hx.1
      · apply hfixBack
        rw [hBop x hx.2]
        exact hopfix _ x hx.2
    ·
      intro b hb x _
      rw [hTB, hTB, map_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      obtain ⟨y, rfl⟩ := hBr γ hγ
      rw [pre_psi]
      exact Q.inj (by rw [map_mul, map_mul]; exact (hcomm0 (1 - f) _ _ hf0 (hBG _ hγ).2 hb).eq)
    ·
      intro a ha x hx
      rw [hsumR a ha, hsumR a ha]
      apply extendByZeroThroughUnitaryFrame_injective Q
      have hx' : ∀ k ∈ K, rtHom D.host.E n k (principalLevelFrame.Hecke₃ Q (GlobalTheory.Hk3.rep V Pr (dd a)) x) =
          principalLevelFrame.Hecke₃ Q (GlobalTheory.Hk3.rep V Pr (dd a)) x := by
        apply hfixBack
        rw [hRop a ha]
        exact hopfix _ x hx.2
      have hx'' : ∀ k ∈ K, rtHom D.host.E n k (principalLevelFrame.Hecke₃ Q B x) = principalLevelFrame.Hecke₃ Q B x := by
        apply hfixBack
        rw [hBop x hx.2]
        exact hopfix _ x hx.2
      rw [hBop _ hx', hRop a ha, hRop a ha, hBop x hx.2]
      exact GlobalTheory.T.sphericalHeckeCombinations_commute_fixedVectors V Pr _ _ _ (rtA V) _ (hfixA x hx.2)

  exact ⟨c, fun x hx hfx => hc x ⟨hx, fun k hk => hfx k (by rw [hKv]; exact hk)⟩⟩
end GlobalTheory.SphScalar
