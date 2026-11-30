-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.stepB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T02:54:21.091744+00:00
-- url     : https://prove2.me/submissions/93f47781-0ee4-4f3c-ae30-89d422f455c3

import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
import Definitions.hex_54.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_ProjKeepsLetter
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_9f.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SlopeOfBinomCombGen
import Definitions.hex_5f.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DigitPartMonomial
import Definitions.hex_1b.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CardLinkIdxMulLe
import Theorems.hex_6e.hex_31.Thm_Formalism_MainNotions_PlaneGram_TwistData_Tset_pair
import Theorems.hex_10.hex_e2.Thm_P2M_Formalism_MainNotions_PlaneGram_TwistData_Dm_nonneg__77fcfcd038a0
import Theorems.hex_75.hex_cd.Thm_P2M_Formalism_MainNotions_PlaneGram_TwistData_Dl_nonneg__c6f8a139e94f
import Theorems.hex_cf.hex_af.Thm_P2M_Formalism_MainNotions_PlaneGram_TwistData_kapD_nonneg__d58e933b9fd6
import Theorems.hex_28.hex_16.Thm_Formalism_MainNotions_PlaneGram_TwistData_card_linkIdx_mul_le
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_21.hex_7c.Thm_Formalism_MainNotions_PlaneGram_approx_of_trunc
import Theorems.hex_8b.hex_96.Thm_Formalism_MainNotions_PlaneGram_bge_dg
import Theorems.hex_40.hex_d2.Thm_Formalism_MainNotions_PlaneGram_bge_mono
import Theorems.hex_c3.hex_60.Thm_Formalism_MainNotions_PlaneGram_bge_monomial
import Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_PlaneGram_cge_mono
import Theorems.hex_57.hex_f3.Thm_Formalism_MainNotions_PlaneGram_cge_of_bge
import Theorems.hex_3e.hex_89.Thm_Formalism_MainNotions_PlaneGram_cge_smul
import Theorems.hex_a7.hex_bd.Thm_Formalism_MainNotions_PlaneGram_cge_zero_iff_Integral
import Theorems.hex_ee.hex_f7.Thm_Formalism_MainNotions_PlaneGram_coeff_dg
import Theorems.hex_91.hex_0a.Thm_Formalism_MainNotions_PlaneGram_costV_ok
import Theorems.hex_9b.hex_41.Thm_Formalism_MainNotions_PlaneGram_exists_of_vBB_zero
import Theorems.hex_eb.hex_07.Thm_Formalism_MainNotions_PlaneGram_fact_ne_zero
import Theorems.hex_27.hex_82.Thm_Formalism_MainNotions_PlaneGram_fact_upper
import Theorems.hex_84.hex_91.Thm_Formalism_MainNotions_PlaneGram_fock_add_right
import Theorems.hex_a2.hex_33.Thm_Formalism_MainNotions_PlaneGram_fock_monomial_right
import Theorems.hex_7b.hex_8d.Thm_Formalism_MainNotions_PlaneGram_fock_smul_right
import Theorems.hex_0c.hex_81.Thm_Formalism_MainNotions_PlaneGram_gaAct_eq_dg
import Theorems.hex_04.hex_97.Thm_Formalism_MainNotions_PlaneGram_mem_PolK_iff
import Theorems.hex_17.hex_1b.Thm_Formalism_MainNotions_PlaneGram_prodProj
import Theorems.hex_b0.hex_4e.Thm_Formalism_MainNotions_PlaneGram_support_dg_subset
import Theorems.hex_b6.hex_af.Thm_Formalism_MainNotions_PlaneGram_two_le_p
import Theorems.hex_48.hex_20.Thm_Formalism_MainNotions_PlaneGram_vala_add
import Theorems.hex_d2.hex_b9.Thm_Formalism_MainNotions_PlaneGram_vala_dg_choose
import Theorems.hex_4f.hex_cb.Thm_Formalism_MainNotions_PlaneGram_vala_iff_Aset
import Theorems.hex_27.hex_d1.Thm_Formalism_MainNotions_PlaneGram_vala_smul
import Theorems.hex_59.hex_fc.Thm_Formalism_MainNotions_PlaneGram_vge_fock
import Theorems.hex_69.hex_ac.Thm_Formalism_MainNotions_PlaneGram_vge_mul
import Theorems.hex_2c.hex_77.Thm_Formalism_MainNotions_PlaneGram_vge_natCast_bound
import Theorems.hex_70.hex_13.Thm_Formalism_MainNotions_PlaneGram_vge_neg
import Theorems.hex_37.hex_bc.Thm_Formalism_MainNotions_PlaneGram_vge_one
import Theorems.hex_83.hex_5f.Thm_Formalism_MainNotions_PlaneGram_vge_p_pow
import Theorems.hex_41.hex_fa.Thm_Formalism_MainNotions_PlaneGram_vge_unit
import Theorems.hex_30.hex_60.Thm_Formalism_MainNotions_PlaneGram_vge_zero_iff
import Theorems.hex_8e.hex_65.Thm_Formalism_MainNotions_PlaneGram_vle_add_of_lt
import Theorems.hex_39.hex_6c.Thm_Formalism_MainNotions_PlaneGram_vle_mono
import Theorems.hex_74.hex_bc.Thm_Formalism_MainNotions_PlaneGram_vle_mul
import Theorems.hex_3a.hex_4f.Thm_Formalism_MainNotions_PlaneGram_vle_pow_p
import Theorems.hex_65.hex_39.Thm_Formalism_MainNotions_PlaneGram_vle_vN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] [CharZero K] {v : AddValuation K (WithTop ℚ)} {p : ℕ} {C0 : ℝ}
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (h1 : 1 ≤ C0) (hV2 : V2 K) (hP : PROJ K v p C0) : StepB K v p C0 := by
  classical
  intro hD D hV hc F hF hF0
  obtain ⟨hr, hJ, hc1, -, -, hthl, hga, hgaε⟩ := hV
  haveI : NeZero D.r := ⟨by omega⟩
  have hp : 2 ≤ p := two_le_p hD
  have hr1 : 1 ≤ D.r := hr
  obtain ⟨⟨α0, hα0, hge0, hle0⟩, hbF⟩ := exists_of_vBB_zero v F hF0
  obtain ⟨hFP, -, hFl⟩ := hF
  obtain ⟨Pr, p1, p2, p3, p4, -, -⟩ := prodProj (r := D.r) D.osg D.dO hP hD D.linkIdx
    (fun x => D.Tset x.1 x.2) (fun x => ⌈D.thl x.1 x.2⌉) (fun x _ y _ => D.Tset_pair x y)
  have hα0d : ∀ i, ldeg α0 i = D.dO i := (mem_PolK_iff _ _).mp hFP α0 hα0
  have hmon : (monomial α0 (1 : K)) ∈ PolK K D.r D.dO := by
    rw [mem_PolK_iff]
    intro β hβ
    have := support_monomial_subset hβ
    rw [Finset.mem_singleton] at this
    rw [this]; exact hα0d
  have hDm := D.Dm_nonneg' hp hr1 h1
  have hDl := D.Dl_nonneg' hp hr1 h1
  have hkap := D.kapD_nonneg' hp hr1
  have hcc : 4 * (D.Dm p C0 + D.Dl p C0 + 3 * D.kapD p) < D.c := hc

  have hY1 : Pr (monomial α0 1) ∈ PolK K D.r D.dO := p1 _ hmon
  have hY2 : ∀ (j : Fin D.J) (m : Fin D.r), m.val + 2 ≤ D.r →
      vala D.osg (D.Tset j m) (D.thl j m) (Pr (monomial α0 1)) := fun j m hm =>
    (vala_iff_Aset _ _ _ _).mpr (p2 _ hmon (j, m) (by simp [TwistData.linkIdx, hm]))
  have hY3 : fock F (Pr (monomial α0 1)) = F.coeff α0 * 1 * (fact α0 : K) := by
    rw [p3 F hFP (fun x hx => ?_) _ hmon, fock_monomial_right]
    have hx' : x.2.val + 2 ≤ D.r := by simpa [TwistData.linkIdx] using hx
    exact (vala_iff_Aset _ _ _ _).mp (hFl x.1 x.2 hx')
  have hY4 : bge v (vN v (fact α0) / 2 - D.Dl p C0) (Pr (monomial α0 1)) := by
    have h := p4 _ hmon _ (bge_monomial v α0 (vge_one v))
    refine bge_mono v ?_ h
    have := D.card_linkIdx_mul_le hp hr1 h1
    linarith
  have hY5 : vle v (vN v (fact α0) / 2) (fock F (Pr (monomial α0 1))) := by
    rw [hY3, mul_one]
    have := vle_mul v hle0 (vle_vN hD (fact_ne_zero α0))
    exact vle_mono v (by linarith) this

  obtain ⟨T, lam, hlam, hT⟩ := hgaε (-1) (Or.inr rfl)
  have hC : CostOK (CostV (K := K) (r := D.r) D.osg Set.univ) :=
    costV_ok _ _ (fun S _ θ F G => vala_add) (fun S _ θ a F => vala_smul a)
  have hch : ∀ (x : D.OL × Fin D.r) (k : ℕ),
      CostV D.osg Set.univ k (fun α : D.OL × Fin D.r →₀ ℕ => ((α x).choose k : K)) :=
    fun x k S _ θ F h => vala_dg_choose hV2 x k h
  obtain ⟨g, hg0, hgc, hgC⟩ := approx_of_trunc (v := v) hC hch T lam hlam (fun α => D.ga α ^ (-1 : ℤ)) hT

  have hsplit : D.gaAct (dg g (Pr (monomial α0 1))) =
      Pr (monomial α0 1) + dg (fun α => D.ga α * g α - 1) (Pr (monomial α0 1)) := by
    rw [gaAct_eq_dg]
    ext α
    rw [coeff_add, coeff_dg, coeff_dg, coeff_dg]
    ring
  have herr : ∀ α, vge v (D.c : ℝ) (D.ga α * g α - 1) := by
    intro α
    have hne : D.ga α ≠ 0 := by
      intro h0
      have := hga α
      rw [h0, AddValuation.map_zero] at this
      exact absurd this (by simp)
    have e : D.ga α * g α - 1 = -(D.ga α * (D.ga α ^ (-1 : ℤ) - g α)) := by
      rw [zpow_neg_one]; field_simp; ring
    rw [e]
    have h2 := vge_mul v (vge_unit v (hga α)).1 ((vge_natCast_bound v D.c _).mpr (hgc α))
    rw [zero_add] at h2
    exact vge_neg v h2
  have hpair : vle v (vN v (fact α0) / 2) (fock F (D.gaAct (dg g (Pr (monomial α0 1))))) := by
    rw [hsplit, fock_add_right]
    refine vle_add_of_lt v hY5 (vge_fock v hbF (bge_dg v herr hY4)) ?_
    linarith

  have ha0 : vN v (fact α0) / 2 ≤ D.n0 v := by
    have := fact_upper hD hα0d
    have h4 : D.n0 v = vN v (∏ i : D.OL, (D.dO i).factorial) / 2 := rfl
    rw [h4]; linarith
  have hx0 : 0 ≤ D.n0 v + D.Dl p C0 - vN v (fact α0) / 2 := by linarith
  have hG2P : dg g (Pr (monomial α0 1)) ∈ PolK K D.r D.dO := by
    rw [mem_PolK_iff]
    intro β hβ
    exact (mem_PolK_iff _ _).mp hY1 β (support_dg_subset g _ hβ)
  have hG2b : bge v (0 + (vN v (fact α0) / 2 - D.Dl p C0)) (dg g (Pr (monomial α0 1))) :=
    bge_dg v (fun α => (vge_zero_iff v _).mpr (hg0 α)) hY4
  refine ⟨((p : K) ^ ⌈D.n0 v + D.Dl p C0 - vN v (fact α0) / 2⌉₊) • dg g (Pr (monomial α0 1)),
    ⟨Submodule.smul_mem _ _ hG2P, ?_⟩, ?_, ?_⟩
  · rw [← cge_zero_iff_Integral]
    have h5 := cge_smul v (vge_p_pow hD ⌈D.n0 v + D.Dl p C0 - vN v (fact α0) / 2⌉₊)
      (cge_of_bge hD hG2P hG2b)
    refine cge_mono v ?_ h5
    have h6 := Nat.le_ceil (D.n0 v + D.Dl p C0 - vN v (fact α0) / 2)
    have h4 : D.n0 v = vN v (∏ i : D.OL, (D.dO i).factorial) / 2 := rfl
    linarith
  · intro j m hm
    have h7 := hgC (D.Tset j m) (Set.mem_univ _) _ _ (hY2 j m hm)
    have e : D.thl j m - ((6 * D.c : ℕ) : ℝ) = D.thl j m - 6 * D.c := by push_cast; ring
    rw [e] at h7
    exact vala_smul _ h7
  · have e1 : fock F (D.gaAct (((p : K) ^ ⌈D.n0 v + D.Dl p C0 - vN v (fact α0) / 2⌉₊) •
        dg g (Pr (monomial α0 1)))) =
        (p : K) ^ ⌈D.n0 v + D.Dl p C0 - vN v (fact α0) / 2⌉₊ *
          fock F (D.gaAct (dg g (Pr (monomial α0 1)))) := by
      simp only [gaAct_eq_dg, map_smul, fock_smul_right]
    rw [e1]
    refine vle_mono v ?_ (vle_pow_p hD _ hpair)
    have h8 := Nat.ceil_lt_add_one hx0
    linarith
end Formalism.MainNotions.PlaneGram
