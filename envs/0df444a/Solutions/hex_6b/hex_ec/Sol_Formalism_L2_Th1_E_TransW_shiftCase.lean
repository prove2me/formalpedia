-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.shiftCase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:48.884385+00:00
-- url     : https://prove2.me/submissions/2acd0895-b14a-4c5f-b651-1647e32906fd

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_f9.hex_8a.Thm_Formalism_L2_Th1_E_TransW_Sim_gaussOne
import Theorems.hex_1a.hex_03.Thm_Formalism_L2_Th1_E_TransW_gaussOne_of_shape
import Theorems.hex_2d.hex_45.Thm_Formalism_L2_Th1_E_TransW_nsmul_ptW
import Theorems.hex_a9.hex_60.Thm_Formalism_L2_Th1_E_TransW_zsmul_ptW
import Theorems.hex_53.hex_e5.Thm_Formalism_L2_Th1_E_TransW_sub_ptW
import Theorems.hex_3a.hex_7c.Thm_Formalism_L2_Th1_E_TransW_hW_sim_hW
import Theorems.hex_ca.hex_d9.Thm_Formalism_L2_Th1_E_TransW_hW_prod
import Theorems.hex_99.hex_02.Thm_Formalism_L2_Th1_E_TransW_half_mem
import Theorems.hex_58.hex_88.Thm_Formalism_L2_Th1_E_TransW_two_mem
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_de.hex_42.Thm_Formalism_ELL_VeluCoordinateMaps_two_mem
import Theorems.hex_a7.hex_38.Thm_Formalism_ELL_WeierstrassChordSeries_two_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_01.hex_13.Thm_Formalism_L2_Th1_E_AnaSysW_cc_gW
import Theorems.hex_76.hex_b5.Thm_Formalism_L2_Th1_E_Shift_py_int
import Theorems.hex_bd.hex_03.Thm_Formalism_L2_Th1_E_Tor_int_mul_mem
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_7f.hex_43.Thm_Formalism_L2_Th1_E_shiftPtsInt
import Theorems.hex_3b.hex_77.Thm_Formalism_L2_Th1_E_shiftUnit
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_d4.hex_8d.Thm_Formalism_L2_Th1_F_opUComm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Formalism.L2.Th1.E.TransW
variable {l : ℕ} [Fact l.Prime] {L : PeriodPair} {ι : ℂ ≃+* ℂ_[l]} {W : WeierstrassCurve ℂ_[l]}
open Classical
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) (hU : Unif l L ι W) (hW : IntCurve W)
    (ω₀ : ℂ) (hω : ω₀ ∈ L.lattice) (hω2 : ω₀ / 2 ∉ L.lattice)
    (hx : ‖px W (ptW l L ι W (ω₀ / 2))‖ ≤ 1)
    (hOne : OneUnit (inW l ι W (th0 L (ω₀ / 2)))) (s : ℂ) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N)
    (hodd : ¬ 2 ∣ N) (hNs : (N : ℂ) * s ∈ L.lattice) : GaussOne (TransW.hW l L ι W (ω₀ / 2) s) := by
  have hz := hZ l L ι W hU
  have hadd := hA l L ι W hU
  have hNP : N • ptW l L ι W s = 0 := by
    rw [nsmul_ptW hA hU]
    exact (hz _).2 hNs
  have hfin : IsOfFinAddOrder (ptW l L ι W s) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, hNP⟩
  have : Finite (AddSubgroup.zmultiples (ptW l L ι W s)) := finite_zmultiples.2 hfin
  have hcard : ‖(Nat.card (AddSubgroup.zmultiples (ptW l L ι W s)) : ℂ_[l])‖ = 1 := by
    rw [Nat.card_zmultiples]
    exact Tor.norm_natCast l (fun h => hlN (h.trans (addOrderOf_dvd_of_nsmul_eq_zero hNP)))
  have hrep : ∀ P ∈ AddSubgroup.zmultiples (ptW l L ι W s),
      ∃ t : ℂ, (N : ℂ) * t ∈ L.lattice ∧ ptW l L ι W t = P := by
    intro P hP
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hP
    refine ⟨(k : ℂ) * s, ?_, (zsmul_ptW hA hU s k).symm⟩
    have e : (N : ℂ) * ((k : ℂ) * s) = (k : ℂ) * ((N : ℂ) * s) := by ring
    rw [e]
    exact Tor.int_mul_mem L k hNs
  have hkill : ∀ P ∈ AddSubgroup.zmultiples (ptW l L ι W s), N • P = 0 := by
    intro P hP
    obtain ⟨t, ht, rfl⟩ := hrep P hP
    rw [nsmul_ptW hA hU]
    exact (hz _).2 ht
  have hSS : ptW l L ι W (ω₀ / 2) + ptW l L ι W (ω₀ / 2) = 0 := by
    rw [← hadd, add_halves]
    exact (hz _).2 hω
  have hS0 : ptW l L ι W (ω₀ / 2) ≠ 0 := fun h => hω2 ((hz _).1 h)
  have hSA : ptW l L ι W (ω₀ / 2) ∉ AddSubgroup.zmultiples (ptW l L ι W s) := by
    intro hmem
    have h1 := hkill _ hmem
    obtain ⟨k, hk⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
    rw [hk, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, hSS, nsmul_zero, zero_add] at h1
    exact hS0 h1
  have hy : ‖py W (ptW l L ι W (ω₀ / 2))‖ ≤ 1 :=
    Shift.py_int W ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩ _ hx
  obtain ⟨hAint, hSint⟩ := shiftPtsInt ℂ_[l] W hW (AddSubgroup.zmultiples (ptW l L ι W s)) hcard
    (ptW l L ι W (ω₀ / 2)) hSA hSS hx hy

  let rep : W.toAffine.Point → ℂ := fun P =>
    if P = 0 then 0 else
      if h : ∃ t : ℂ, (N : ℂ) * t ∈ L.lattice ∧ ptW l L ι W t = P then h.choose else 0
  have rep0 : rep 0 = 0 := if_pos rfl
  have repS : ∀ P ∈ AddSubgroup.zmultiples (ptW l L ι W s),
      (N : ℂ) * rep P ∈ L.lattice ∧ ptW l L ι W (rep P) = P := by
    intro P hP
    by_cases h0 : P = 0
    · subst h0
      rw [rep0, mul_zero]
      exact ⟨zero_mem _, (hz 0).2 (zero_mem _)⟩
    · have h := hrep P hP
      have e : rep P = h.choose := by
        change (if P = 0 then 0 else
          if h : ∃ t : ℂ, (N : ℂ) * t ∈ L.lattice ∧ ptW l L ι W t = P then h.choose else 0) = _
        rw [if_neg h0, dif_pos h]
      rw [e]
      exact h.choose_spec
  have hsys : IsShiftSys W (AddSubgroup.zmultiples (ptW l L ι W s)) (ptW l L ι W (ω₀ / 2))
      (fun P => TransW.hW l L ι W (ω₀ / 2) (rep P)) (fun Q => ι (opU L (rep Q) (sgStar L) 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · change OneUnit (TransW.hW l L ι W (ω₀ / 2) (rep 0))
      rw [rep0]
      have e : opU L 0 (th0 L (ω₀ / 2)) = th0 L (ω₀ / 2) := by
        funext z
        exact (Formalism.L2.Th1.F.opUComm L _ z).1
      rw [TransW.hW, e]
      exact hOne
    · intro Q hQ hQ0
      have h := (hS l L ι W hU (piW l L ι W hA hU) (fun _ => rfl)).2.1 (rep Q)
        (by
          change ptW l L ι W (rep Q) ≠ 0
          rw [(repS Q hQ).2]
          exact hQ0)
      rwa [AnaSysW.cc_gW] at h
    · intro P hP Q hQ hQ0
      have hPQ := add_mem hP hQ
      have hPQ' := sub_mem hP hQ
      have key := hW_prod hS hA hU (ω₀ / 2) (2 * N) (by omega) (half_mem hω N) hω2
        (rep (P + Q)) (rep (P - Q)) (rep P) (rep Q)
        (two_mem (repS _ hPQ).1) (two_mem (repS _ hPQ').1) (two_mem (repS _ hP).1)
        (two_mem (repS _ hQ).1)
        (by
          rw [← hz, sub_ptW hA hU, hadd, (repS _ hPQ).2, (repS _ hP).2, (repS _ hQ).2, sub_self])
        (by
          rw [← hz, sub_ptW hA hU, sub_ptW hA hU, (repS _ hPQ').2, (repS _ hP).2, (repS _ hQ).2,
            sub_self])
        (by
          rw [(repS Q hQ).2]
          exact hQ0)
        (by
          intro hmem
          have h1 := (hz _).2 hmem
          rw [hadd, (repS _ hP).2] at h1
          apply hSA
          rw [← neg_eq_of_add_eq_zero_right h1]
          exact neg_mem hP)
      obtain ⟨ρ, hρ, hk⟩ := key
      refine ⟨ρ, hρ, ?_⟩
      rw [hadd, (repS _ hP).2, (repS _ hQ).2] at hk
      rw [hk, map_mul]
      ring
  obtain ⟨hn, ho⟩ := (shiftUnit ℂ_[l] W hW (AddSubgroup.zmultiples (ptW l L ι W s)) hcard
    (ptW l L ι W (ω₀ / 2)) hSA hAint hSint _ _ hsys).2 (ptW l L ι W s)
    (AddSubgroup.mem_zmultiples _)
  have hs := repS _ (AddSubgroup.mem_zmultiples (ptW l L ι W s))
  refine (hW_sim_hW l L ι W (ω₀ / 2) s (rep (ptW l L ι W s)) (2 * N) (by omega) (two_mem hNs)
    (two_mem hs.1) (half_mem hω N) hω2 ?_).gaussOne (gaussOne_of_shape hn ho)
  rw [← hz, sub_ptW hA hU, hs.2, sub_self]
end Formalism.L2.Th1.E.TransW
