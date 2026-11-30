-- Prove2me | solution 1 for GlobalTheory.TorsionFormCover.coverSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:32.93705+00:00
-- url     : https://prove2.me/submissions/7545a28a-8f33-4a34-8868-541ee2f052d6

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodicStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecompositionStatement
import Definitions.hex_f3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinearStatement
import Definitions.hex_83.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibreStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_TorsionFormCover_finite_quotient
import Theorems.hex_a6.hex_d8.Thm_GlobalTheory_TorsionFormCover_setIntegral_eq_smul_of_le
import Theorems.hex_e9.hex_18.Thm_GlobalTheory_TorsionFormCover_setIntegral_finset_sum_of_periodic
import Theorems.hex_a4.hex_13.Thm_GlobalTheory_TorsionFormCover_setIntegral_eq_zero_of_twist
import Theorems.hex_8a.hex_3b.Thm_GlobalTheory_TorsionFormCover_exists_twist_decomposition
import Theorems.hex_51.hex_37.Thm_GlobalTheory_TorsionFormCover_per_add
import Theorems.hex_06.hex_f3.Thm_GlobalTheory_TorsionFormCover_continuous_per
import Theorems.hex_80.hex_52.Thm_GlobalTheory_TorsionFormCover_continuous_strN
import Theorems.hex_7a.hex_1c.Thm_P2M_GlobalTheory_TorsionFormCover_twistFactor_of_mem__7e5b379c8c07
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_TorsionFormCover_twistFactor_of_mem
import Theorems.hex_0d.hex_1f.Thm_GlobalTheory_TorsionFormCover_addChar_ne_zero
import Theorems.hex_d0.hex_f1.Thm_GlobalTheory_TorsionFormCover_strN_smul_sum
import Theorems.hex_f0.hex_26.Thm_GlobalTheory_TorsionFormCover_phi_sum
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_TorsionFormCover_isMellinDeriv_sum
import Theorems.hex_fb.hex_2f.Thm_GlobalTheory_TorsionFormCover_tendstoLocallyUniformly_sum
import Theorems.hex_c4.hex_70.Thm_GlobalTheory_TorsionFormCover_curv_sum
import Theorems.hex_24.hex_e4.Thm_GlobalTheory_CoverDecomp_per_add
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7b.hex_7e.Thm_GlobalTheory_TwistIntegral_setIntegral_eq_zero_of_twist
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_80.hex_a9.Thm_GlobalTheory_setIntegral_finset_sum_of_periodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionFormCover
namespace GlobalTheory.TorsionFormCover
theorem _root_.solution : CoverSum := by
  intro E _ _ _ g n B τ M M' j h hDat hM hle β b hb T hT
  classical
  obtain ⟨hτ, hM', hfac, hmet⟩ := hDat
  haveI : Finite (M' ⧸ M.submoduleOf M') := finite_quotient M M' hM hM' hle
  haveI : Fintype (AddChar (M' ⧸ M.submoduleOf M') ℂ) := Fintype.ofFinite _
  have hT' : ∀ χ, ∃ F, IsHeatTrace τ M' (twistFactor M M' χ j) h β b F ∧
      ∀ S, IsMellinDeriv (fun u => F u S) (T χ S) := hT
  choose F hF hMel using hT'
  have hF' : ∀ χ, ∃ D : Set (Fl g), IsAddFundamentalDomain M' D volume ∧ ∀ u > 0, ∃ K,
      IsHeatKernel τ M' (twistFactor M M' χ j) h β b u D K ∧
        F χ u = phi (∫ x in D, strN (K 1 (per (τ b) x) (per (τ b) x))) := hF
  choose D hD hK using hF'
  choose K hKh hKF using hK
  have hMl : IsLat M := hM
  obtain ⟨hdisc, hzl⟩ := hM
  have hD0 : IsAddFundamentalDomain M (GlobalTheory.latticeDomain M) volume :=
    GlobalTheory.isAddFundamentalDomain_latticeDomain M volume
  obtain ⟨c, hc0, hc⟩ := setIntegral_eq_smul_of_le M M' hMl hM' hle _ hD0
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0
  have hKc : ∀ χ u (hu : u > 0) t, t > 0 →
      Continuous (fun p : (Fin g → ℂ) × (Fin g → ℂ) => K χ u hu t p.1 p.2) := by
    intro χ u hu t ht
    exact (hKh χ u hu).1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨ht, mem_univ _⟩)
  have hfacne : ∀ χ (l : Fl g) (hl : l ∈ M') (w : Fin g → ℂ), twistFactor M M' χ j l (b, w) ≠ 0 := by
    intro χ l hl w
    rw [twistFactor_of_mem' χ j hl]
    exact mul_ne_zero (addChar_ne_zero _ _) ((hfac.1 l hl).2 (b, w) ⟨hb, mem_univ _⟩)
  unfold IsTorsionForm IsHeatTrace
  refine ⟨fun u => ∑ χ, F χ u, ⟨GlobalTheory.latticeDomain M, hD0, fun u hu => ?_⟩, fun S => ?_⟩
  swap
  · have e : (∑ᶠ χ, T χ) S = ∑ χ, T χ S := by rw [finsum_eq_sum_of_fintype, Finset.sum_apply]
    rw [e]
    have := isMellinDeriv_sum Finset.univ (fun χ u => F χ u S) (fun χ => T χ S) fun χ _ => hMel χ S
    simp only [Finset.sum_apply]
    exact this
  refine ⟨fun t z z' => ((c : ℂ)⁻¹) • ∑ χ, K χ u hu t z z', ?_, ?_⟩
  · unfold IsHeatKernel
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (ContDiffOn.sum (s := Finset.univ)
        (f := fun χ (a : ℝ × (Fin g → ℂ) × (Fin g → ℂ)) => K χ u hu a.1 a.2.1 a.2.2)
        fun χ _ => (hKh χ u hu).1).const_smul ((c : ℂ)⁻¹)
    · intro t ht l hl z z'
      beta_reduce
      have e1 : ∀ χ, K χ u hu t (z + per (τ b) l) z' = j l (b, z) • K χ u hu t z z' := fun χ => by
        rw [((hKh χ u hu).2.1 t ht l (hle hl) z z').1, twistFactor_of_mem hle χ j hl]
      have e2 : ∀ χ, j l (b, z') • K χ u hu t z (z' + per (τ b) l) = K χ u hu t z z' := fun χ => by
        rw [← twistFactor_of_mem hle χ j hl]; exact ((hKh χ u hu).2.1 t ht l (hle hl) z z').2
      refine ⟨?_, ?_⟩
      · simp only [e1, ← Finset.smul_sum]; rw [smul_comm]
      · rw [smul_comm, Finset.smul_sum]; simp only [e2]
    · intro t ht z z' w
      beta_reduce
      have hd := HasDerivAt.fun_sum (u := Finset.univ) (A := fun χ t' => K χ u hu t' z z' w)
        fun χ _ => (hKh χ u hu).2.2.1 t ht z z' w
      have hd2 := hd.const_smul ((c : ℂ)⁻¹)
      have hsm : ∀ χ, ContDiff ℝ ∞ (fun y => K χ u hu t y z' w) := fun χ =>
        contDiff_iff_contDiffAt.2 fun y => by
          have hA : ContDiffAt ℝ ∞ (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) => K χ u hu a.1 a.2.1 a.2.2)
              (t, y, z') := (hKh χ u hu).1.contDiffAt (prod_mem_nhds (Ioi_mem_nhds ht) univ_mem)
          have hB : ContDiffAt ℝ ∞ (fun y' : Fin g → ℂ => (t, y', z')) y :=
            contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
          exact (((ContinuousLinearMap.apply ℂ (Ext (n + n + g)) w).restrictScalars ℝ).contDiff.contDiffAt).comp y
            (ContDiffAt.comp (g := fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) => K χ u hu a.1 a.2.1 a.2.2)
            (f := fun y' : Fin g → ℂ => (t, y', z')) y hA hB)
      have e1 : (fun t' => ((c : ℂ)⁻¹ • ∑ χ, K χ u hu t' z z') w) =
          fun t' => (c : ℂ)⁻¹ • ∑ χ, K χ u hu t' z z' w := by
        funext t'; simp [ContinuousLinearMap.sum_apply]
      have e : (fun y => ((c : ℂ)⁻¹ • ∑ χ, K χ u hu t y z') w) =
          fun y => ∑ χ, (c : ℂ)⁻¹ • K χ u hu t y z' w := by
        funext y; simp [ContinuousLinearMap.sum_apply, Finset.smul_sum]
      rw [e1, e, curv_sum hτ hmet.1 hmet.2.1 β b hb u Finset.univ (fun _ => (c : ℂ)⁻¹) _
        (fun χ _ => hsm χ) z]
      refine hd2.congr_deriv ?_
      simp [Finset.smul_sum]
    · intro f hf
      obtain ⟨Fc, hFc, hsum⟩ := exists_twist_decomposition hfac hle b hb f hf
      have hlim := tendstoLocallyUniformly_sum Finset.univ
        (fun χ _ => (hKh χ u hu).2.2.2 (Fc χ) (hFc χ))
      have hf' : (fun z => ∑ χ, Fc χ z) = f := by
        funext z; rw [← hsum z, finsum_eq_sum_of_fintype]
      rw [hf'] at hlim
      have key : ∀ t > 0, ∀ z, ∫ x in GlobalTheory.latticeDomain M,
          ((c : ℂ)⁻¹ • ∑ χ, K χ u hu t z (per (τ b) x)) (f (per (τ b) x)) =
          ∑ χ, ∫ x in D χ, K χ u hu t z (per (τ b) x) (Fc χ (per (τ b) x)) := by
        intro t ht z
        set ψ : AddChar (M' ⧸ M.submoduleOf M') ℂ → AddChar (M' ⧸ M.submoduleOf M') ℂ →
            Fl g → Ext (n + n + g) :=
          fun χ χ' x => K χ u hu t z (per (τ b) x) (Fc χ' (per (τ b) x)) with hψ
        have hpc := continuous_per (τ b)
        have hψc : ∀ χ χ', Continuous (ψ χ χ') := fun χ χ' =>
          ((hKc χ u hu t ht).comp (continuous_const.prodMk hpc)).clm_apply
            ((hFc χ').1.continuous.comp hpc)
        have hA : ∀ χ χ' (l : Fl g) (hl : l ∈ M') x,
            ψ χ χ' (x + l) = twistFactor M M' χ' j l (b, per (τ b) x) •
              K χ u hu t z (per (τ b) x + per (τ b) l) (Fc χ' (per (τ b) x)) ∧
            ψ χ χ' x = twistFactor M M' χ j l (b, per (τ b) x) •
              K χ u hu t z (per (τ b) x + per (τ b) l) (Fc χ' (per (τ b) x)) := by
          intro χ χ' l hl x
          constructor
          · simp only [hψ, per_add, (hFc χ').2 l hl, map_smul]
          · simp only [hψ]
            rw [← ((hKh χ u hu).2.1 t ht l hl z (per (τ b) x)).2, ContinuousLinearMap.smul_apply]
        have hMper : ∀ χ χ' (l : Fl g), l ∈ M → ∀ x, ψ χ χ' (x + l) = ψ χ χ' x := by
          intro χ χ' l hl x
          obtain ⟨h1, h2⟩ := hA χ χ' l (hle hl) x
          rw [h1, h2, twistFactor_of_mem hle χ' j hl, twistFactor_of_mem hle χ j hl]
        have off : ∀ χ χ', χ' ≠ χ → ∫ x in GlobalTheory.latticeDomain M, ψ χ χ' x = 0 := by
          intro χ χ' hne
          obtain ⟨q, hq⟩ : ∃ q, χ' q ≠ χ q := by
            by_contra hcon; push_neg at hcon; exact hne (DFunLike.ext χ' χ hcon)
          obtain ⟨⟨l, hl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          refine setIntegral_eq_zero_of_twist M hMl _ hD0 _ (ψ χ χ') l
            (χ' (Submodule.Quotient.mk ⟨l, hl⟩) * (χ (Submodule.Quotient.mk ⟨l, hl⟩))⁻¹)
            (hMper χ χ') (fun x => ?_) ?_
          · obtain ⟨h1, h2⟩ := hA χ χ' l hl x
            rw [h1, h2, smul_smul, twistFactor_of_mem' χ' j hl, twistFactor_of_mem' χ j hl]
            congr 1
            rw [mul_assoc, ← mul_assoc (χ _)⁻¹, inv_mul_cancel₀ (addChar_ne_zero _ _), one_mul]
          · intro h1
            exact hq ((mul_inv_eq_one₀ (addChar_ne_zero _ _)).1 h1)
        have diag : ∀ χ, ∫ x in GlobalTheory.latticeDomain M, ψ χ χ x = c • ∫ x in D χ, ψ χ χ x := by
          intro χ
          refine hc _ (ψ χ χ) (hψc χ χ) (fun l hl x => ?_) (D χ) (hD χ)
          obtain ⟨h1, h2⟩ := hA χ χ l hl x
          rw [h1, h2]
        have hfx : ∀ x, f (per (τ b) x) = ∑ χ', Fc χ' (per (τ b) x) := fun x => by
          rw [← hsum, finsum_eq_sum_of_fintype]
        have e1 : (fun x => ((c : ℂ)⁻¹ • ∑ χ, K χ u hu t z (per (τ b) x)) (f (per (τ b) x))) =
            fun x => (c : ℂ)⁻¹ • ∑ p : AddChar (M' ⧸ M.submoduleOf M') ℂ ×
              AddChar (M' ⧸ M.submoduleOf M') ℂ, ψ p.1 p.2 x := by
          funext x
          rw [hfx x, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
            Fintype.sum_prod_type]
          simp only [hψ, map_sum]
        rw [e1, integral_smul, setIntegral_finset_sum_of_periodic M hMl _ hD0 _ Finset.univ (fun (p : AddChar (M' ⧸ M.submoduleOf M') ℂ × AddChar (M' ⧸ M.submoduleOf M') ℂ) x => ψ p.1 p.2 x)
          (fun p _ => hψc _ _) (fun p _ l hl x => hMper p.1 p.2 l hl x), Fintype.sum_prod_type]
        have e4 : ∀ χ, ∑ χ', ∫ x in GlobalTheory.latticeDomain M, ψ χ χ' x =
            ∫ x in GlobalTheory.latticeDomain M, ψ χ χ x :=
          fun χ => Finset.sum_eq_single χ (fun χ' _ hne => off χ χ' hne) (by simp)
        simp only [e4, diag]
        rw [Finset.smul_sum]
        simp only [← Complex.coe_smul, smul_smul, inv_mul_cancel₀ hcC, one_smul, hψ]
      intro U hU x
      obtain ⟨V, hV, hev⟩ := hlim U hU x
      refine ⟨V, hV, ?_⟩
      filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2 y hy
      beta_reduce
      rw [key t h2 y]
      exact h1 y hy
  · beta_reduce
    have hdiagc : ∀ χ, Continuous fun x => strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)) :=
      fun χ => continuous_strN.comp
        ((hKc χ u hu 1 one_pos).comp ((continuous_per _).prodMk (continuous_per _)))
    have hdiagp : ∀ χ, ∀ l ∈ M', ∀ x, strN (K χ u hu 1 (per (τ b) (x + l)) (per (τ b) (x + l))) =
        strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)) := by
      intro χ l hl x
      obtain ⟨k1, -⟩ := (hKh χ u hu).2.1 1 one_pos l hl (per (τ b) x) (per (τ b) x + per (τ b) l)
      obtain ⟨-, k2⟩ := (hKh χ u hu).2.1 1 one_pos l hl (per (τ b) x) (per (τ b) x)
      rw [per_add, k1, k2]
    have e2 : ∀ χ, ∫ x in GlobalTheory.latticeDomain M, strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)) =
        c • ∫ x in D χ, strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)) := fun χ =>
      hc _ _ (hdiagc χ) (hdiagp χ) (D χ) (hD χ)
    have e3 : (fun x => strN ((c : ℂ)⁻¹ • ∑ χ, K χ u hu 1 (per (τ b) x) (per (τ b) x))) =
        fun x => (c : ℂ)⁻¹ • ∑ χ, strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)) := by
      funext x; exact strN_smul_sum _ _ _
    rw [e3, integral_smul, setIntegral_finset_sum_of_periodic M hMl _ hD0 _ Finset.univ
      (fun χ x => strN (K χ u hu 1 (per (τ b) x) (per (τ b) x)))
      (fun χ _ => hdiagc χ) (fun χ _ l hl x => hdiagp χ l (hle hl) x)]
    simp only [e2, ← Complex.coe_smul, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hcC, one_smul,
      phi_sum]
    exact Finset.sum_congr rfl fun χ _ => hKF χ u hu
end GlobalTheory.TorsionFormCover
