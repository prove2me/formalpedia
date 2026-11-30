-- Prove2me | solution 1 for GlobalTheory.DegCnt.LiftS.dual_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:46.185102+00:00
-- url     : https://prove2.me/submissions/55b1ea32-b9c2-4e92-b37f-2d12fbf4316e

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_DegCnt_LiftS_ipow_star
import Theorems.hex_7c.hex_95.Thm_GlobalTheory_DegCnt_LiftS_trans_apply
import Theorems.hex_02.hex_77.Thm_GlobalTheory_DegCnt_LiftS_qI_apply
import Theorems.hex_44.hex_24.Thm_GlobalTheory_DegCnt_LiftS_projectionOntoDualIsotropicSpan_orthogonal_anisotropic
import Theorems.hex_ce.hex_4f.Thm_GlobalTheory_DegCnt_LiftS_q_Ist
import Theorems.hex_9e.hex_2e.Thm_GlobalTheory_DegCnt_LiftS_Pst_le
import Theorems.hex_e4.hex_f7.Thm_GlobalTheory_DegCnt_LiftS_hermFramePairNormalForm_anisotropic_mem_referenceLattice
import Theorems.hex_44.hex_10.Thm_GlobalTheory_DegCnt_LiftS_pair_ideal
import Theorems.hex_5a.hex_f4.Thm_GlobalTheory_DegCnt_LiftS_coef_mem
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.LiftS
namespace GlobalTheory.DegCnt.LiftS
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)
    (𝔫 : Ideal (𝓞 K)) (hn : ∀ x ∈ 𝔫, ∃ y ∈ 𝔫, (y : K) = star (x : K)) (τ : 𝓞 K) (s : V ≃ₗ[K] V)
    (hF : ∀ x y, H.B (s x) (s y) = H.B x y) (Q : Submodule (𝓞 K) V)
    (hQ : ∀ b : Fin r, ∀ t ∈ N.aa b, s.symm (t • N.F.e b.castSucc) ∈ Q) (hzQ : N.F.z ∈ Q)
    (hc1 : ∀ x ∈ Q, s x - x ∈ 𝔫 • N.P0) (h' : V) (hh' : h' ∈ 𝔫 • N.P0)
    (eh : (N.T : K) • h' = s N.F.z - N.F.z) (x : V) (hx : x ∈ Pst N) (hx' : x ∈ N.Ist) :
    trans H (s N.F.z - N.F.z) N.F.z N.T τ (qI N (s x)) - x ∈ 𝔫 • N.P0 := by
  have hT0 : ((N.T : ℕ) : K) ≠ 0 := by rw [← N.hT]; exact N.F.hT
  have hyx : qI N (s x) - x ∈ 𝔫 • Pst N := by
    rw [show qI N (s x) - x = qI N (s x - x) by rw [map_sub, q_Ist N hx'], qI_apply]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hb' : N.j ≤ b.val := (Finset.mem_filter.1 hb).2
    refine coef_mem N 𝔫 b hb' _ fun u hu => ?_
    have hsu : star u ∈ N.aa b := by
      show star u ∈ ipow N.𝔡 _
      exact ipow_star N.𝔡 N.𝔡_ne N.𝔡_star _ hu
    have hv : s.symm (star u • N.F.e b.castSucc) ∈ Q := hQ b (star u) hsu
    have hd : star u • N.F.e b.castSucc - s.symm (star u • N.F.e b.castSucc) ∈ 𝔫 • N.P0 := by
      have h1 := hc1 _ hv
      rwa [LinearEquiv.apply_symm_apply] at h1
    obtain ⟨m, hm, hmx⟩ := pair_ideal N 𝔫 hn hx hd
    refine ⟨-m, 𝔫.neg_mem hm, ?_⟩
    have e2 : H.B x (s.symm (star u • N.F.e b.castSucc)) = H.B (s x) (star u • N.F.e b.castSucc) := by
      rw [← hF x, LinearEquiv.apply_symm_apply]
    have e3 : ∀ v, H.B v (star u • N.F.e b.castSucc) = u * H.B v (N.F.e b.castSucc) := by
      intro v
      rw [LinearMap.map_smulₛₗ, starRingEnd_apply, star_star, smul_eq_mul]
    rw [map_sub, e2, e3, e3] at hmx
    show algebraMap (𝓞 K) K (-m) = _
    rw [map_neg]
    show -((m : K)) = _
    rw [hmx]
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hyP : qI N (s x) ∈ Pst N := by
    have h2 := (Pst N).add_mem hx (Submodule.smul_le_right hyx)
    rwa [show x + (qI N (s x) - x) = qI N (s x) by abel] at h2
  obtain ⟨m, hm, hmy⟩ := pair_ideal N 𝔫 hn hyP hh'
  have hyz : H.B (qI N (s x)) N.F.z = 0 := projectionOntoDualIsotropicSpan_orthogonal_anisotropic N (s x)
  have hBh : ((N.T : ℕ) : K)⁻¹ * H.B (qI N (s x)) (s N.F.z - N.F.z) = (m : K) := by
    rw [← eh, LinearMap.map_smulₛₗ, starRingEnd_apply, star_natCast, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hT0, one_mul, hmy]
  rw [trans_apply, hyz, mul_zero, zero_smul, sub_zero, hBh, ← eh]
  have c1 : (m : K) • N.F.z = m • N.F.z := algebraMap_smul K m N.F.z
  have c2 : ((τ : K) * (m : K)) • (((N.T : ℕ) : K) • h') = (τ * m * (N.T : 𝓞 K)) • h' := by
    rw [smul_smul, ← algebraMap_smul K (τ * m * (N.T : 𝓞 K)) h', map_mul, map_mul, map_natCast]
  rw [c1, c2, show ∀ a b c d : V, a + b + c - d = (a - d) + b + c from fun a b c d => by abel]
  exact add_mem (add_mem (Submodule.smul_mono le_rfl (Pst_le N) hyx)
    (Submodule.smul_mem_smul hm (hermFramePairNormalForm_anisotropic_mem_referenceLattice N))) (Submodule.smul_mem _ _ hh')
end GlobalTheory.DegCnt.LiftS
