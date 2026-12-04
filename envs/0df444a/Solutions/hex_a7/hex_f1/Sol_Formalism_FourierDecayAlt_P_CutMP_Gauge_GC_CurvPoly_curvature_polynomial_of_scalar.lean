-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.curvature_polynomial_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:54:24.901456+00:00
-- url     : https://prove2.me/submissions/b86f673e-12e3-418a-b2d1-82d76ffce50e

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Theorems.hex_71.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_congr
import Theorems.hex_61.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_mono
import Theorems.hex_d1.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_add
import Theorems.hex_a4.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_const_mul
import Theorems.hex_75.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_mul_const
import Theorems.hex_7d.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_mul
import Theorems.hex_06.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_plt_monomial
import Theorems.hex_a8.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_plt_sum
import Theorems.hex_a1.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_plt_affine
import Theorems.hex_ff.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_polyIn_of_plt
import Theorems.hex_aa.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_plt_kap
import Theorems.hex_2d.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_expand
import Theorems.hex_fd.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_ml_expand
import Theorems.hex_bf.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_C1
import Theorems.hex_9d.hex_84.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_C2
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_ce.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul_const
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_d6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul_const
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
theorem _root_.solution : GTCCurvPolyOfScal := by
  intro hS P A _ _ _ d hRel hk hTT
  obtain ⟨m, hm⟩ : ∃ m, P.k = m + 2 := ⟨P.k - 2, by omega⟩
  have hsc := hS P hk
  choose cw hcw using fun ρ => (hsc ρ).1
  choose cx hcx using fun ρ => (hsc ρ).2.1
  have hex := fun ρ => (hsc ρ).2.2
  have scalPLT : ∀ {N : ℕ} {g : ℂ → ℂ} (c : ℕ → ℂ), (∀ u, g u = ∑ i ∈ Finset.range N, u ^ i * c i) → PLT N g :=
    fun c h => ⟨c, fun u => by rw [h u]; simp only [smul_eq_mul]⟩
  have hxEx : ∀ ex : Finset ℕ, (∃ l ∈ ex, l ∈ Finset.Icc 1 (P.k - 1)) →
      PLT (m + 1) (fun u => d.κ (fun ρ => M.xEx P ex ρ u)) := by
    intro ex hex'
    refine plt_kap d.κ (fun ρ u => M.xEx P ex ρ u) fun ρ => ?_
    obtain ⟨c, hc⟩ := hex ρ ex hex'
    exact scalPLT c (fun u => by rw [hc u, show P.k - 1 = m + 1 by omega])
  have hS21 : PLT (m + 1) (fun u => d.weightedSumBis u) := by
    unfold Q.NFData.weightedSumBis
    exact plt_sum _ fun l hl => (hxEx {l} ⟨l, Finset.mem_singleton_self l, hl⟩).const_mul (d.SS l)
  have hS12 : PLT (m + 1) (fun u => d.S12 u) := by
    unfold Q.NFData.S12
    exact plt_sum _ fun l hl => (hxEx {l} ⟨l, Finset.mem_singleton_self l, hl⟩).mul_const (star (d.SS l))
  have hS4 : PLT (m + 1) (fun u => d.S4 u) := by
    unfold Q.NFData.S4
    exact plt_sum _ fun l hl => plt_sum _ fun j _ =>
      (hxEx {l, j} ⟨l, Finset.mem_insert_self l _, hl⟩).const_mul (star (d.SS l) * d.SS j)
  have hm0 : PLT 2 (fun u => d.L.m0 u) :=
    (plt_affine (-(d.L.ζ * d.L.GGi)) (-d.L.nabs + (1 / 2 : ℂ) • (d.L.ζ * d.L.GGi))).congr fun u => by
      unfold R.LevelData.m0
      simp only [← Algebra.smul_def]
      module
  have hl0 : PLT 2 (fun u => d.L.l0 u) :=
    (plt_affine (-(d.L.ζb * d.L.GGi)) (-d.L.nab - (1 / 2 : ℂ) • (d.L.ζb * d.L.GGi))).congr fun u => by
      unfold R.LevelData.l0
      simp only [← Algebra.smul_def]
      module
  set K := d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) with hK
  set X' : ℂ → A := fun u => d.κ (fun ρ => ∑ i ∈ Finset.range m, u ^ i * cx ρ i) with hX'def
  have hx : ∀ u, d.x u = u ^ (m + 1) • (1 : A) + u ^ m • K + X' u := by
    intro u
    unfold Q.NFData.x
    rw [show (fun ρ => M.xC P ρ u) = u ^ (m + 1) • (1 : M.Ty P → ℂ) + u ^ m • (fun ρ => ((absTy P ρ : ℝ) : ℂ)) +
        (fun ρ => ∑ i ∈ Finset.range m, u ^ i * cx ρ i) from funext fun ρ => by
          rw [hcx ρ u, show P.k - 1 = m + 1 by omega, show P.k - 2 = m by omega]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          ring]
    rw [map_add, map_add, map_smul, map_smul, map_one]
  have hX' : PLT m X' := plt_kap d.κ _ (fun ρ => scalPLT (cx ρ) (fun u => rfl))
  have hxP : PLT (m + 2) (fun u => d.x u) :=
    (((plt_monomial (m + 1) (1 : A)).add ((plt_monomial m K).mono (by omega))).add (hX'.mono (by omega))).congr
      fun u => hx u
  set W' : ℂ → A := fun u => d.κ (fun ρ => ∑ i ∈ Finset.range P.k, u ^ i * cw ρ i) with hW'def
  have hw : ∀ u, d.κ (fun ρ => M.wC P ρ u) = u ^ (m + 3) • algebraMap ℂ A (-(P.TT : ℂ)) +
      u ^ (m + 2) • d.κ (fun ρ => (P.TT : ℂ) * (((absTy P ρ : ℝ) : ℂ) - 1 - sumU P)) + W' u := by
    intro u
    rw [show (fun ρ => M.wC P ρ u) = u ^ (m + 3) • algebraMap ℂ (M.Ty P → ℂ) (-(P.TT : ℂ)) +
        u ^ (m + 2) • (fun ρ => (P.TT : ℂ) * (((absTy P ρ : ℝ) : ℂ) - 1 - sumU P)) +
        (fun ρ => ∑ i ∈ Finset.range P.k, u ^ i * cw ρ i) from funext fun ρ => by
          rw [hcw ρ u, hm]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply]]
    rw [map_add, map_add, map_smul, map_smul, AlgHom.commutes]
  have hW' : PLT (m + 2) W' := plt_kap d.κ _ (fun ρ => scalPLT (cw ρ) (fun u => by rw [hm]))
  have hC1 : d.L.GG * (d.L.ζ * d.L.GGi * (d.L.ζb * d.L.GGi)) + d.L.GGi * algebraMap ℂ A (-(P.TT : ℂ)) = 1 := by
    have := C1 d; rwa [hTT] at this
  have hmain := expand m d.L.GG d.L.GGi K _ _ _ _ _ (ThetaC d) (fun u => d.x u)
    (fun u => d.κ (fun ρ => M.wC P ρ u)) (fun u => d.L.m0 u * d.L.l0 u) X' W' hx hX' hw hW' (ml_expand d) hC1
    (C2 d hRel hTT)
  have hlow : PLT (m + 2) (fun u => d.L.GG * d.L.m0 u * d.L.GGi * d.weightedSumBis u + d.S12 u * d.L.l0 u +
      d.L.GGi * d.S4 u) := by
    have t1 := ((hm0.const_mul d.L.GG).mul (a := 1) (b := m) (hS21.const_mul d.L.GGi)).mono (show 1 + m + 1 ≤ m + 2 by omega)
    have t2 := (hS12.mul (a := m) (b := 1) hl0)
    have t3 := (hS4.const_mul d.L.GGi).mono (show m + 1 ≤ m + 2 by omega)
    exact ((t1.add t2).add t3).congr fun u => by simp only [mul_assoc]
  constructor
  · rw [show P.k - 1 = m + 1 by omega]
    apply polyIn_of_plt
    refine (hmain.add hlow).congr fun u => ?_
    have hQ : d.QQ u 0 0 = d.L.GGi * (d.κ fun ρ => M.wC P ρ u) + d.L.GG * d.x u * d.L.m0 u * d.L.l0 u +
        d.L.GG * d.L.m0 u * d.L.GGi * d.weightedSumBis u + d.S12 u * d.L.l0 u + d.L.GGi * d.S4 u := by
      simp [Q.NFData.QQ]
    rw [hQ, hm]
    simp only [mul_assoc]
    abel
  · rw [hm]
    apply polyIn_of_plt
    have t := ((hxP.const_mul d.L.GG).mul (a := m + 1) (b := 1) hl0).add (hS21.mono (show m + 1 ≤ m + 1 + 1 + 1 by omega))
    refine t.congr fun u => ?_
    simp [Q.NFData.QQ]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
