-- Prove2me | solution 1 for Formalism.L2.Pj.res_ker_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:55.882559+00:00
-- url     : https://prove2.me/submissions/69f84138-177f-4f55-a2a0-d4774ab66bf5

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Theorems.hex_98.hex_60.Thm_P2M_Formalism_L2_Pj_evW___a22b3c58d1a9
import Theorems.hex_ef.hex_9c.Thm_Formalism_L2_Pj_evL_eq_zero_of_mem
import Theorems.hex_93.hex_14.Thm_Formalism_L2_Pj_toE_eq_top
import Theorems.hex_27.hex_dc.Thm_Formalism_L2_Pj_eq_zero_of_ord_top
import Theorems.hex_67.hex_f5.Thm_Formalism_L2_Pj_curve_span_mem_Jid
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1b.hex_d5.Thm_Formalism_L2_Pj_SecPt_lift_Jid
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_04.hex_73.Thm_Formalism_L2_Pj_isDVRAt_of_ring
import Theorems.hex_8f.hex_70.Thm_Formalism_L2_Pj_isUnif_of_ring
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_b5.hex_21.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_zero
import Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution (hfd : FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w))
    (hred : IsReduced (OsK (xplus X E hM) la G.w)) {g0 : B.Cusp j wF} (CM : CurveModel G la g0)
    (hg0 : ∀ ζ, (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0)) ≠ 0)
    (x : ↥(HK (xplus X E hM) la G.w wF))
    (hx : ιW hs (x : Lw (xplus X E hM) la G.w) ∈ Ideal.span (Set.range fun i : Fin (WeightFamilies.dimY D j) =>
        ιW hs (sfr (xplus X E hM) la G.w i.succ : Lw (xplus X E hM) la G.w))) :
    toA0K (xplus X E hM) la G.w wF x = 0 := by
  have hU := isUnif_of_ring (G := G) hfd
  have hD : ∀ ζ : PtsG G la, IsDVRAt ζ := isDVRAt_of_ring hfd hred
  have hz : ∀ ζ, (hs ζ).lift (x : Lw (xplus X E hM) la G.w) = 0 := fun ζ => by
    rw [← evW_ι]; exact evL_eq_zero_of_mem hs hx ζ
  obtain ⟨m, a, ha⟩ := CM.base_form_local x
  have hJh : ((CM.h : ↥(Frac0 (xplus X E hM) la G.w)) - 1) ∈ Jid (xplus X E hM) la G.w := by
    have := curve_span_mem_Jid CM CM.h_one
    rwa [Subalgebra.coe_sub, Subalgebra.coe_one] at this
  have hlh : ∀ ζ, (hs ζ).lift (((CM.h : ↥(Frac0 (xplus X E hM) la G.w))) : Lw (xplus X E hM) la G.w) = 1 :=
    fun ζ => by
      have h1 := (hs ζ).lift_Jid hJh
      rwa [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one, sub_eq_zero] at h1
  have hla : ∀ ζ, (hs ζ).lift (((a : ↥(Frac0 (xplus X E hM) la G.w))) : Lw (xplus X E hM) la G.w) = 0 :=
    fun ζ => by
      have h1 := congrArg (hs ζ).lift ha
      rw [map_mul, map_mul, map_pow, hlh ζ, hz ζ, one_pow, mul_zero, (hs ζ).lift_alg] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (hg0 ζ)
  have hoa : toOsK (xplus X E hM) la G.w (a : ↥(Frac0 (xplus X E hM) la G.w)) = 0 := by
    apply eq_zero_of_ord_top hU
    intro ζ
    have h1 := (hs ζ).ord (a : ↥(Frac0 (xplus X E hM) la G.w))
    rw [hla ζ, nval_zero] at h1
    exact toE_eq_top h1
  have haJ : (a : ↥(Frac0 (xplus X E hM) la G.w)) ∈ Jid (xplus X E hM) la G.w :=
    (toOsK_eq_zero_iff _ _ _ _).1 hoa
  have hJm : (CM.h : ↥(Frac0 (xplus X E hM) la G.w)) ^ m - 1 ∈ Jid (xplus X E hM) la G.w := by
    rw [← toOsK_eq_zero_iff, map_sub, map_pow, map_one]
    have : toOsK (xplus X E hM) la G.w (CM.h : ↥(Frac0 (xplus X E hM) la G.w)) = 1 := by
      rw [← sub_eq_zero, ← map_one (toOsK (xplus X E hM) la G.w), ← map_sub]
      exact (toOsK_eq_zero_iff _ _ _ _).2 hJh
    rw [this, one_pow, sub_self]
  have hg' : algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w)
      (emb (xplus X E hM) la G.N (X.inc wF g0)) ∈ HK (xplus X E hM) la G.w wF := by
    rw [← frac_zero]
    exact frac_mem_HK _ _ _ (by rw [addL_zero]; exact emb_mem_Vw _ _ _ wF g0)
  let g' : ↥(HK (xplus X E hM) la G.w wF) := ⟨_, hg'⟩
  have e3 : (CM.h : ↥(Frac0 (xplus X E hM) la G.w)) ^ m • x = (a : ↥(Frac0 (xplus X E hM) la G.w)) • g' := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
      SubmonoidClass.coe_pow]
    exact ha
  have e1 : toA0K (xplus X E hM) la G.w wF (((CM.h : ↥(Frac0 (xplus X E hM) la G.w)) ^ m - 1) • x) = 0 :=
    (reduction_eq_zero_iff_mem_ideal_smul _ _ _ _ _).2 (Submodule.smul_mem_smul hJm Submodule.mem_top)
  have e2 : toA0K (xplus X E hM) la G.w wF ((a : ↥(Frac0 (xplus X E hM) la G.w)) • g') = 0 :=
    (reduction_eq_zero_iff_mem_ideal_smul _ _ _ _ _).2 (Submodule.smul_mem_smul haJ Submodule.mem_top)
  calc toA0K (xplus X E hM) la G.w wF x
      = toA0K (xplus X E hM) la G.w wF ((CM.h : ↥(Frac0 (xplus X E hM) la G.w)) ^ m • x) -
          toA0K (xplus X E hM) la G.w wF (((CM.h : ↥(Frac0 (xplus X E hM) la G.w)) ^ m - 1) • x) := by
        rw [← map_sub, sub_smul, one_smul, sub_sub_cancel]
    _ = 0 := by rw [e3, e2, e1, sub_zero]
end Formalism.L2.Pj
