-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.mem_innerLattice_of_referenceLattice_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:34.949573+00:00
-- url     : https://prove2.me/submissions/7f56460f-9cb2-492d-9a67-27d095da06ed

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_DegCnt_MidLayer_isotropicMeet_le_jointSpan
import Theorems.hex_9b.hex_91.Thm_GlobalTheory_DegCnt_MidLayer_wSp_le_uPerp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_a8.hex_d4.Thm_Formalism_HermitianLatticeCounting_P_isotropicMeet_le_jointSpan
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_67.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_right
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_74.hex_c3.Thm_Formalism_HermitianLatticeCounting_P_pairing_isotropicSpan_lastVector
import Theorems.hex_99.hex_51.Thm_Formalism_HermitianLatticeCounting_P_pairing_lastVector_lastVector
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_02.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_e_mem_X
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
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


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
namespace GlobalTheory.DegCnt.MidLayer
section Lattice
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Lattice
section Ideals
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
end Ideals
section Geometry
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
private theorem geo_lemma_3 {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)
    (M : Submodule (𝓞 K) V)
    (h1 : ∀ a : Fin r, ∀ t ∈ N.aa a, t • N.F.e a.castSucc ∈ M)
    (h2 : ∀ a : Fin r, a.val < N.j → ∀ t ∈ N.aa a, t • N.F'.e a.castSucc ∈ M)
    (h3 : ∀ t ∈ (1 : Submodule (𝓞 K) K), t • N.F.z ∈ M)
    (h4 : ∀ a : Fin r, N.j ≤ a.val → ∀ t ∈ ipow N.𝔡 ((r : ℤ) - a.val), t • N.ist a ∈ M) :
    N.P0 ≤ M := by
  unfold NF.P0 line
  refine sup_le (sup_le (sup_le (iSup_le fun a => ?_) (iSup₂_le fun a ha => ?_)) ?_)
    (iSup₂_le fun a ha => ?_)
  · exact Submodule.map_le_iff_le_comap.2 fun t ht => by simpa using h1 a t ht
  · exact Submodule.map_le_iff_le_comap.2 fun t ht => by simpa using h2 a ha t ht
  · exact Submodule.map_le_iff_le_comap.2 fun t ht => by simpa using h3 t ht
  · exact Submodule.map_le_iff_le_comap.2 fun t ht => by simpa using h4 a ha t ht
end Geometry
end GlobalTheory.DegCnt.MidLayer
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution (hc : IsCompl N.Wt N.Pi) (hw : wSp N.F N.F' = N.Wt ⊔ II N.F N.F')
    (hn : N.Wn = N.Wt ⊔ Submodule.span K {N.F.z}) (hP : N.Pi = V0 N.F N.F' ⊔ N.Ist)
    {Λ : Submodule (𝓞 K) V} (hz : N.F.z ∈ Λ ⊔ rs (𝓞 K) N.F.X) {u : V}
    (hu : u ∈ N.Ref (latL N.F N.F' Λ)) (hu' : u ∈ wSp N.F N.F') : u ∈ flagPairDefinitePartLattice N.F N.F' Λ := by
  have huW : u ∈ wSp N.F N.F' := hu'
  show u ∈ (rs (𝓞 K) (uPerp N.F N.F') ⊓ (Λ ⊔ rs (𝓞 K) N.F.X)) ⊓ rs (𝓞 K) (wSp N.F N.F')
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨wSp_le_uPerp N.F N.F' huW, ?_⟩, hu'⟩
  unfold NF.Ref at hu
  obtain ⟨p, hp, l, hl, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨hlL, hlWn⟩ := Submodule.mem_inf.1 hl
  have hlL2 : l ∈ rs (𝓞 K) (uPerp N.F N.F') ⊓ (Λ ⊔ rs (𝓞 K) N.F.X) := hlL
  have hlL' : l ∈ Λ ⊔ rs (𝓞 K) N.F.X := (Submodule.mem_inf.1 hlL2).2
  have hlWn' : l ∈ N.Wn := hlWn
  rw [hn, Submodule.mem_sup] at hlWn'
  obtain ⟨w2, hw2, y2, hy2, hl2⟩ := hlWn'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
  have huW' := huW
  rw [hw, Submodule.mem_sup] at huW'
  obtain ⟨w1, hw1, i, hi, hu1⟩ := huW'
  have hz0 : N.F.z ∈ V0 N.F N.F' := Formalism.HermitianLatticeCounting.P.lastVector_mem_jointSpan_left N.F N.F'
  have hPi : N.P0 ≤ rs (𝓞 K) N.Pi := by
    apply geo_lemma_3 N
    · intro a t _
      show t • _ ∈ N.Pi
      rw [hP]
      exact Submodule.smul_mem _ t
        (Submodule.mem_sup_left (Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left N.F N.F' (Formalism.HermitianLatticeCounting.P.e_mem_X N.F a)))
    · intro a _ t _
      show t • _ ∈ N.Pi
      rw [hP]
      exact Submodule.smul_mem _ t
        (Submodule.mem_sup_left (Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_right N.F N.F' (Formalism.HermitianLatticeCounting.P.e_mem_X N.F' a)))
    · intro t _
      show t • _ ∈ N.Pi
      rw [hP]
      exact Submodule.smul_mem _ t (Submodule.mem_sup_left hz0)
    · intro a ha t _
      show t • _ ∈ N.Pi
      rw [hP]
      exact Submodule.smul_mem _ t (Submodule.mem_sup_right (Submodule.subset_span ⟨a, ha, rfl⟩))
  have hpPi : p ∈ N.Pi := hPi hp
  have hpe : p = (w1 - w2) + (i - c • N.F.z) := by
    have : p = (w1 + i) - (w2 + c • N.F.z) := by rw [hu1, hl2]; abel
    rw [this]; abel
  have hiV0 : i - c • N.F.z ∈ V0 N.F N.F' :=
    sub_mem (isotropicMeet_le_jointSpan N.F N.F' hi) (Submodule.smul_mem _ c hz0)
  have hiPi : i - c • N.F.z ∈ N.Pi := by rw [hP]; exact Submodule.mem_sup_left hiV0
  have hwPi : w1 - w2 ∈ N.Pi := by
    have : w1 - w2 = p - (i - c • N.F.z) := by rw [hpe]; abel
    rw [this]; exact sub_mem hpPi hiPi
  have hw0 : w1 - w2 = 0 := Submodule.disjoint_def.1 hc.disjoint _ (sub_mem hw1 hw2) hwPi
  have hp2 : p = i - c • N.F.z := by rw [hpe, hw0, zero_add]
  have hzz : N.F'.z = N.c • N.F.z := N.same (Fin.last r) (by simp [N.j_le])
  have hc0 : star N.c ≠ 0 := by
    intro h0
    have := N.c_norm
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hB' : ∀ a : Fin r, H.B (N.F'.e a.castSucc) N.F.z = 0 := by
    intro a
    have h0 := Formalism.HermitianLatticeCounting.P.pairing_isotropicSpan_lastVector N.F' (Formalism.HermitianLatticeCounting.P.e_mem_X N.F' a)
    rw [hzz, map_smulₛₗ, starRingEnd_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc0
  let φ : V →ₗ[𝓞 K] K := (H.B.flip N.F.z).restrictScalars (𝓞 K)
  have hφ : ∀ v, φ v = H.B v N.F.z := fun v => rfl
  have hP0 : N.P0 ≤ Submodule.comap φ (Submodule.span (𝓞 K) {-N.F.T}) := by
    apply geo_lemma_3 N
    · intro a t _
      rw [Submodule.mem_comap, hφ, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Formalism.HermitianLatticeCounting.P.pairing_isotropicSpan_lastVector N.F (Formalism.HermitianLatticeCounting.P.e_mem_X N.F a), mul_zero]
      exact Submodule.zero_mem _
    · intro a _ t _
      rw [Submodule.mem_comap, hφ, map_smul, LinearMap.smul_apply, smul_eq_mul, hB' a, mul_zero]
      exact Submodule.zero_mem _
    · intro t ht
      obtain ⟨γ, rfl⟩ := Submodule.mem_one.1 ht
      rw [Submodule.mem_comap, hφ, map_smul, LinearMap.smul_apply, smul_eq_mul, Formalism.HermitianLatticeCounting.P.pairing_lastVector_lastVector]
      exact Submodule.mem_span_singleton.2 ⟨γ, by rw [Algebra.smul_def]⟩
    · intro a ha t _
      rw [Submodule.mem_comap, hφ, map_smul, LinearMap.smul_apply, smul_eq_mul, ← H.herm,
        N.normalForm_dual_orthogonal_last a ha, star_zero, mul_zero]
      exact Submodule.zero_mem _
  have hT : N.F.T ≠ 0 := N.F.hT
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.1 (hP0 hp)
  have hiX : i ∈ N.F.X := (Submodule.mem_inf.1 hi).1
  have e1 : H.B p N.F.z = c * N.F.T := by
    rw [hp2, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Formalism.HermitianLatticeCounting.P.pairing_isotropicSpan_lastVector N.F hiX, Formalism.HermitianLatticeCounting.P.pairing_lastVector_lastVector]
    ring
  rw [hφ, e1, Algebra.smul_def] at hγ
  have hcγ : c = algebraMap (𝓞 K) K (-γ) := by
    rw [map_neg]
    apply mul_right_cancel₀ hT
    rw [← hγ]
    ring
  have hcz : c • N.F.z ∈ Λ ⊔ rs (𝓞 K) N.F.X := by
    rw [hcγ, algebraMap_smul]
    exact Submodule.smul_mem _ _ hz
  rw [hp2]
  exact add_mem (sub_mem (Submodule.mem_sup_right hiX) hcz) hlL'
end GlobalTheory.DegCnt.MidLayer
