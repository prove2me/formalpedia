-- Prove2me | solution 1 for Formalism.MainNotions.J.K1core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:49.578266+00:00
-- url     : https://prove2.me/submissions/3ca6ab41-edaf-4585-bffa-c963586639d4

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Theorems.hex_4c.hex_b3.Thm_Formalism_MainNotions_J_cc_pmap
import Theorems.hex_71.hex_89.Thm_Formalism_MainNotions_J_expS_eq_Ex
import Theorems.hex_2e.hex_90.Thm_Formalism_MainNotions_J_expMv_eq_Ex
import Theorems.hex_84.hex_d8.Thm_Formalism_MainNotions_J_pmap_map
import Theorems.hex_c0.hex_28.Thm_Formalism_MainNotions_J_mmap_map
import Theorems.hex_df.hex_fe.Thm_Formalism_MainNotions_J_cc_logF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_86.Thm_Formalism_MainNotions_J_Ex_neg_mul
import Theorems.hex_8f.hex_d1.Thm_Formalism_MainNotions_J_cc_dg
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_J_descent
import Theorems.hex_be.hex_f7.Thm_Formalism_MainNotions_J_hs_dg
import Theorems.hex_d1.hex_c0.Thm_Formalism_MainNotions_J_map_Ex
import Theorems.hex_ca.hex_a7.Thm_Formalism_MainNotions_J_map_dg
import Theorems.hex_65.hex_4c.Thm_Formalism_MainNotions_J_subst_Ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
variable {p}
namespace Formalism.MainNotions.J
theorem _root_.solution {ι : Type} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] (Oc : Subring Kc)
    (witt_mem_integers_Cp : ∀ x : WW p, algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) x) ∈ Oc)
    (iC : Kc →+* ℂ_[p]) (iC_int : ∀ x : Kc, x ∈ Oc ↔ ‖iC x‖ ≤ 1)
    (th : PowerSeries (WW p)) (th_zero : PowerSeries.constantCoeff th = 0) (th_unit : IsUnit (PowerSeries.coeff 1 th))
    (lgE : PowerSeries ℂ_[p])
    (th_log : PowerSeries.subst
      (PowerSeries.map (iC.comp ((algebraMap (K0 p) Kc).comp (algebraMap (WW p) (K0 p)))) th)
      (PowerSeries.map (iC.comp (algebraMap (K0 p) Kc)) (logF p)) = lgE)
    (Ph : MvPowerSeries ι (K0 p)) (hPh : constantCoeff Ph = 0) (Th : MvPowerSeries ι Kc)
    (hInt : IntegralMv (subst (diagS lgE) (map iC Th) *
      expMv (subst (diagS lgE) (map (iC.comp (algebraMap (K0 p) Kc)) Ph)))) :
    ∃ U : MvPowerSeries ι Kc, Th = map (algebraMap (K0 p) Kc) (expS p (-Ph)) * U ∧ IntR Oc (inParamK p Kc U) := by
  classical
  set φ : WW p →+* Kc := (algebraMap (K0 p) Kc).comp (algebraMap (WW p) (K0 p)) with hφ
  set th' : PowerSeries Kc := PowerSeries.map φ th with hth'
  set lg : PowerSeries Kc := PowerSeries.map (algebraMap (K0 p) Kc) (logF p) with hlg
  have hth'0 : PowerSeries.constantCoeff th' = 0 := cc_pmap φ th_zero
  have hlg0 : PowerSeries.constantCoeff lg = 0 := cc_pmap _ (cc_logF p)
  set ps : PowerSeries (WW p) := th.substInvOfIsUnit th_unit with hps
  have hps0 : PowerSeries.constantCoeff ps = 0 := PowerSeries.constantCoeff_substInvOfIsUnit th th_unit
  have hinv0 : PowerSeries.subst ps th = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right th th_zero th_unit
  set ps' : PowerSeries Kc := PowerSeries.map φ ps with hps'
  have hps'0 : PowerSeries.constantCoeff ps' = 0 := cc_pmap φ hps0
  have hps'O : ∀ n, PowerSeries.coeff n ps' ∈ Oc := by
    intro n
    rw [hps', PowerSeries.coeff_map]
    exact witt_mem_integers_Cp _
  have hinv : PowerSeries.subst ps' th' = PowerSeries.X := by
    have h1 := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hps0) (h := φ) th
    rw [hinv0] at h1
    exact h1.symm.trans (PowerSeries.map_X φ)
  have hlgK0 : PowerSeries.constantCoeff (PowerSeries.subst th' lg) = 0 := by
    have hs : HasSubst (fun _ : Unit => th') := by
      first
      | exact PowerSeries.HasSubst.of_constantCoeff_zero' hth'0
      | exact ⟨fun _ => by rw [show MvPowerSeries.constantCoeff th' = 0 from hth'0]; exact IsNilpotent.zero,
          fun d => Set.toFinite _⟩
    exact MvPowerSeries.constantCoeff_subst_eq_zero hs (fun _ => hth'0) hlg0
  have hlgE : PowerSeries.map iC (PowerSeries.subst th' lg) = lgE := by
    have h1 := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hth'0) (h := iC) lg
    refine h1.trans ?_
    rw [← th_log]
    show PowerSeries.subst (PowerSeries.map iC (PowerSeries.map φ th))
      (PowerSeries.map iC (PowerSeries.map (algebraMap (K0 p) Kc) (logF p))) = _
    rw [pmap_map, pmap_map]
  have hlgE0 : PowerSeries.constantCoeff lgE = 0 := by
    rw [← hlgE]
    exact cc_pmap iC hlgK0
  have hc : constantCoeff (map (iC.comp (algebraMap (K0 p) Kc)) Ph) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hPh, map_zero]
  have hc' := MvPowerSeries.constantCoeff_subst_eq_zero (hs_dg hlgE0) (cc_dg hlgE0) hc
  have hE : subst (diagS lgE) (map (iC.comp (algebraMap (K0 p) Kc)) (expS p Ph)) =
      expMv (subst (diagS lgE) (map (iC.comp (algebraMap (K0 p) Kc)) Ph)) := by
    rw [expS_eq_Ex p hPh, map_Ex _ hPh, subst_Ex (hs_dg hlgE0) hc, expMv_eq_Ex p hc']
  refine ⟨map (algebraMap (K0 p) Kc) (expS p Ph) * Th, ?_, ?_⟩
  · have hn : constantCoeff (-Ph) = 0 := by rw [map_neg, hPh, neg_zero]
    rw [← mul_assoc, ← map_mul, expS_eq_Ex p hn, expS_eq_Ex p hPh, Ex_neg_mul hPh, map_one, one_mul]
  · have hInt' : IntegralMv (subst (diagS lgE) (map iC (map (algebraMap (K0 p) Kc) (expS p Ph) * Th))) := by
      rw [map_mul, mmap_map, MvPowerSeries.subst_mul (hs_dg hlgE0), hE, mul_comm]
      exact hInt
    have key : map iC (subst (diagS (PowerSeries.subst th' lg))
        (map (algebraMap (K0 p) Kc) (expS p Ph) * Th)) =
        subst (diagS lgE) (map iC (map (algebraMap (K0 p) Kc) (expS p Ph) * Th)) := by
      rw [MvPowerSeries.map_subst (hs_dg hlgK0)]
      congr 1
      funext i
      rw [map_dg, hlgE]
    intro n
    refine descent Oc th' lg ps' hth'0 hps'0 hps'O hinv hlg0 _ (fun m => ?_) n
    rw [iC_int]
    have hm := hInt' m
    rw [← key, MvPowerSeries.coeff_map] at hm
    exact hm
end Formalism.MainNotions.J
