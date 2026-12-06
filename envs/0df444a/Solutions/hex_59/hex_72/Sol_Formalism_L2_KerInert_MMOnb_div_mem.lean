-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:19.083829+00:00
-- url     : https://prove2.me/submissions/5f28c3e0-7f2e-4c2c-a683-4387c42bb413

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_ed.hex_c4.Thm_Formalism_L2_KerInert_MMOnb_trace_natCast_mul
import Theorems.hex_cb.hex_83.Thm_Formalism_L2_KerInert_MMOnb_PZ_zmul
import Theorems.hex_43.hex_f3.Thm_Formalism_L2_KerInert_MMOnb_PZ_sub
import Theorems.hex_9e.hex_07.Thm_Formalism_L2_KerInert_MMOnb_PZ_int
import Theorems.hex_3c.hex_9b.Thm_Formalism_L2_KerInert_MMOnb_coord_of_OK
import Theorems.hex_af.hex_25.Thm_Formalism_L2_KerInert_MMOnb_okK_of_int
import Theorems.hex_5b.hex_86.Thm_Formalism_L2_KerInert_MMOnb_trace_rat_mul
import Theorems.hex_a4.hex_93.Thm_Formalism_L2_KerInert_MMOnb_tE_add_l
import Theorems.hex_c8.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_tE_add_r
import Theorems.hex_1b.hex_90.Thm_Formalism_L2_KerInert_MMOnb_tE_swap
import Theorems.hex_e5.hex_5d.Thm_Formalism_L2_KerInert_MMOnb_InC_add
import Theorems.hex_d0.hex_78.Thm_Formalism_L2_KerInert_MMOnb_InC_bE
import Theorems.hex_42.hex_7c.Thm_Formalism_L2_KerInert_MMOnb_oprj_orth
import Theorems.hex_7a.hex_d2.Thm_Formalism_L2_KerInert_MMOnb_oprj_pair
import Theorems.hex_00.hex_31.Thm_Formalism_L2_KerInert_MMOnb_oprj_mp
import Theorems.hex_dd.hex_5f.Thm_Formalism_L2_KerInert_MMOnb_coeK_nat
import Theorems.hex_ba.hex_9e.Thm_Formalism_L2_KerInert_MMOnb_coeK_rat
import Theorems.hex_0b.hex_58.Thm_Formalism_L2_KerInert_MMOnb_tE_bmul_l
import Theorems.hex_c0.hex_75.Thm_Formalism_L2_KerInert_MMOnb_tE_bmul_r
import Theorems.hex_d1.hex_93.Thm_Formalism_BasicNotions_factMMUnimodular
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_4d.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_K_repr
import Theorems.hex_bf.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_K_repr
import Theorems.hex_f5.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_s_sq
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d7.hex_e4.Thm_UpperTheory_Reformulated_B_CanonicalTranslateJets_K_repr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (D : D7) (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (e : Fin k → D.host.E) (u : Fin k → ℚ)
    (hpd : Nat.Coprime (2 * D.host.d) p)
    (s : Fin k → ℕ) (hs : ∀ i, Nat.Coprime (s i) p) (hsm : ∀ i, (s i : D.host.E) * e i ∈ AAs D)
    (h2 : ∀ i j, i ≠ j → Algebra.trace D.host.K D.host.E (e i * D.host.conj (e j)) = 0)
    (hu : ∀ i, 0 < u i ∧ ¬ (p : ℤ) ∣ (u i).num ∧ ¬ p ∣ (u i).den ∧
      Algebra.trace D.host.K D.host.E (e i * D.host.conj (e i)) = ((u i : ℚ) : D.host.K))
    (hPZ : ∀ z, InC D p e z → ∃ q : ℚ, Algebra.trace D.host.K D.host.E (z * D.host.conj z) = ((q : ℚ) : D.host.K) ∧ PZ p q)
    {x : D.host.E} (hx : InC D p e x) : InC D p e (x * (p : D.host.E)⁻¹) := by
  obtain ⟨⟨s0, hs0, hx0⟩, hxo⟩ := hx
  have hxC : InC D p e x := ⟨⟨s0, hs0, hx0⟩, hxo⟩
  have hpinv : x * (p : D.host.E)⁻¹ = (((p : ℚ)⁻¹ : ℚ) : D.host.E) * x := by push_cast; ring
  refine ⟨⟨2 * D.host.d * s0, Nat.Coprime.mul hpd hs0, ?_⟩, fun i => ?_⟩
  swap
  · rw [hpinv, mul_assoc, trace_rat_mul, hxo i, mul_zero]
  apply (factMMUnimodular D.R D.host _).2
  intro w hw
  have hvC : InC D p e (oprj D e u w) :=
    ⟨oprj_mp p s hs hsm hu w hw, oprj_orth h2 (fun i => ⟨(hu i).1, (hu i).2.2.2⟩) w⟩
  have hT : Algebra.trace D.host.K D.host.E (x * D.host.conj w) =
      Algebra.trace D.host.K D.host.E (x * D.host.conj (oprj D e u w)) := oprj_pair hxo w
  obtain ⟨α, β, hαβ⟩ := CS.K_repr D
    ((Algebra.trace D.host.K D.host.E (x * D.host.conj (oprj D e u w)) : D.host.K) : D.host.E)
    (Algebra.trace D.host.K D.host.E (x * D.host.conj (oprj D e u w))).2
  obtain ⟨qx, hqx, px⟩ := hPZ x hxC
  obtain ⟨qv, hqv, pv⟩ := hPZ _ hvC
  obtain ⟨q1, hq1, p1⟩ := hPZ _ (InC_add D p e hxC hvC)
  obtain ⟨q2, hq2, p2⟩ := hPZ _ (InC_add D p e hxC (InC_bE D p e hvC))
  have hcT : D.host.conj ((Algebra.trace D.host.K D.host.E (x * D.host.conj (oprj D e u w)) : D.host.K) : D.host.E) =
      (α : D.host.E) - (β : D.host.E) * D.host.sqd := by
    rw [hαβ, map_add, map_mul, map_ratCast, map_ratCast, G0.conj_b]; ring
  have hcb : D.host.conj (D.host.sqd) = -D.host.sqd := G0.conj_b D
  have hsq : (D.host.sqd) ^ 2 = -(D.host.d : D.host.E) := CS.s_sq D

  have ex1 : ((q1 : ℚ) : D.host.E) = (qx : D.host.E) + (qv : D.host.E) + 2 * (α : D.host.E) := by
    have h := congrArg (fun z : D.host.K => (z : D.host.E)) hq1
    rw [tE_add_l, tE_add_r, tE_add_r, tE_swap D x (oprj D e u w), hqx, hqv, coeK_rat, coeK_rat, coeK_rat, hcT, hαβ] at h
    linear_combination -h
  have ex2 : ((q2 : ℚ) : D.host.E) = (qx : D.host.E) + (D.host.d : D.host.E) * (qv : D.host.E) +
      2 * (D.host.d : D.host.E) * (β : D.host.E) := by
    have h := congrArg (fun z : D.host.K => (z : D.host.E)) hq2
    rw [tE_add_l, tE_add_r, tE_add_r, tE_bmul_r, tE_bmul_l, tE_bmul_l, tE_bmul_r, tE_swap D x (oprj D e u w), hqx, hqv,
      coeK_rat, coeK_rat, coeK_rat, hcT, hαβ, hcb] at h
    linear_combination -h - (2 * (β : D.host.E) + (qv : D.host.E)) * hsq
  have r1 : 2 * α = q1 - qx - qv := by
    apply Rat.cast_injective (α := D.host.E)
    push_cast
    linear_combination -ex1
  have r2 : 2 * (D.host.d : ℚ) * β = q2 - qx - (D.host.d : ℤ) * qv := by
    apply Rat.cast_injective (α := D.host.E)
    push_cast
    linear_combination -ex2
  have pA : PZ p (2 * α) := by rw [r1]; exact PZ_sub p (PZ_sub p p1 px) pv
  have pB : PZ p (2 * (D.host.d : ℚ) * β) := by rw [r2]; exact PZ_sub p (PZ_sub p p2 px) (PZ_zmul p _ pv)

  obtain ⟨ω, hω⟩ := (factMMUnimodular D.R D.host _).1 hx0 w hw
  have e3 : (((ω : D.host.K)) : D.host.E) = ((s0 * α : ℚ) : D.host.E) + ((s0 * β : ℚ) : D.host.E) * D.host.sqd := by
    have h := congrArg (fun z : D.host.K => (z : D.host.E)) hω
    rw [show (((ω : D.host.K)) : D.host.E) = ((algebraMap (𝓞 D.host.K) D.host.K ω : D.host.K) : D.host.E) from rfl, h,
      mul_assoc, trace_natCast_mul, hT, IntermediateField.coe_mul, coeK_nat, hαβ]
    push_cast
    ring
  obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := coord_of_OK D ω (s0 * α) (s0 * β) e3
  have pm1 : (p : ℤ) ∣ m1 := by
    apply PZ_int p
    rw [← hm1]
    have := PZ_zmul p (s0 : ℤ) pA
    convert this using 1
    push_cast; ring
  have pm2 : (p : ℤ) ∣ m2 := by
    apply PZ_int p
    rw [← hm2]
    have := PZ_zmul p (s0 : ℤ) pB
    convert this using 1
    push_cast; ring
  obtain ⟨a1, ha1⟩ := pm1
  obtain ⟨a2, ha2⟩ := pm2
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ea1 : (a1 : ℚ) = 2 * (s0 * α) / p := by
    have h' : (m1 : ℚ) = (p : ℚ) * a1 := by exact_mod_cast ha1
    rw [hm1, h']; field_simp
  have ea2 : (a2 : ℚ) = 2 * D.host.d * (s0 * β) / p := by
    have h' : (m2 : ℚ) = (p : ℚ) * a2 := by exact_mod_cast ha2
    rw [hm2, h']; field_simp
  obtain ⟨ω', hω'⟩ := okK_of_int D (D.host.d * a1) a2
  refine ⟨ω', ?_⟩
  apply Subtype.ext
  show (((ω' : D.host.K)) : D.host.E) = _
  rw [hω']
  have eq1 : ((2 * D.host.d * s0 : ℕ) : D.host.E) * (x * (p : D.host.E)⁻¹) * D.host.conj w =
      ((2 * D.host.d * s0 / p : ℚ) : D.host.E) * (x * D.host.conj w) := by
    push_cast; ring
  rw [eq1, trace_rat_mul, IntermediateField.coe_mul, coeK_rat, hT, hαβ]
  have ha1E : ((a1 : ℤ) : D.host.E) = ((2 * (s0 * α) / p : ℚ) : D.host.E) := by
    rw [← ea1]; push_cast; rfl
  have ha2E : ((a2 : ℤ) : D.host.E) = ((2 * D.host.d * (s0 * β) / p : ℚ) : D.host.E) := by
    rw [← ea2]; push_cast; rfl
  push_cast
  rw [ha1E, ha2E]
  push_cast
  ring
end Formalism.L2.KerInert.MMOnb
