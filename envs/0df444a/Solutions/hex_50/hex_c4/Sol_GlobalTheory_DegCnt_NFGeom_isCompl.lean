-- Prove2me | solution 1 for GlobalTheory.DegCnt.NFGeom.isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:58:56.151077+00:00
-- url     : https://prove2.me/submissions/970d0f56-485b-4065-8b35-0cdd1b5f00c7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Theorems.hex_ea.hex_45.Thm_GlobalTheory_DegCnt_NFGeom_Dl_ne
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_6a.hex_2e.Thm_GlobalTheory_DegCnt_NFGeom_Pi_eq
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_DegCnt_NFGeom_isLift
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_DegCnt_NFGeom_Wt_inf_Pi
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_B_swap0
import Theorems.hex_28.hex_df.Thm_Formalism_HermitianLatticeCounting_P_Dl_solveL
import Theorems.hex_77.hex_37.Thm_Formalism_HermitianLatticeCounting_P_Dl_swap
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_67.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_right
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_74.hex_c3.Thm_Formalism_HermitianLatticeCounting_P_pairing_isotropicSpan_lastVector
import Theorems.hex_99.hex_51.Thm_Formalism_HermitianLatticeCounting_P_pairing_lastVector_lastVector
import Theorems.hex_bc.hex_ef.Thm_Formalism_HermitianLatticeCounting_P_z_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.HermitianLatticeCounting.P
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.NFGeom
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
namespace GlobalTheory.DegCnt.NFGeom
namespace _root_.GlobalTheory.DegCnt.NFGeom
theorem _root_.solution [FiniteDimensional K V] :
    IsCompl N.Wt N.Pi := by
  have hfull := _root_.GlobalTheory.DegCnt.NFGeom.full N
  unfold _root_.Formalism.HermitianLatticeCounting.S6.NFFull at hfull
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    exact (Submodule.mem_bot K).2 (_root_.GlobalTheory.DegCnt.NFGeom.Wt_inf_Pi N h1 h2)
  · have hDl := _root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N
    have hbII : ∀ b : Fin r, N.j ≤ b.val → ∀ u ∈ N.F'.X,
        H.B (N.F.e b.castSucc) u = 0 := by
      intro b hb u hu
      have hm := _root_.GlobalTheory.DegCnt.NFGeom.e_mem_II N b hb
      unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hm
      exact _root_.Formalism.HermitianLatticeCounting.P.X_iso _ (Submodule.mem_inf.1 hm).2 hu
    have hF8 := hfull.2.2.2.2.2.2.2.1
    have hL3 : ∀ (w : V), (∀ y ∈ _root_.Formalism.HermitianLatticeCounting.S6.V0 N.F N.F',
        (H.B y) w = 0) → w ∈ N.Wt ⊔
          _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
      have hL := _root_.GlobalTheory.DegCnt.NFGeom.isLift N
      unfold _root_.Formalism.HermitianLatticeCounting.S6.IsLift at hL
      exact hL.2.2
    have hPi := _root_.GlobalTheory.DegCnt.NFGeom.Pi_eq N
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hc0 : N.c ≠ 0 := left_ne_zero_of_mul_eq_one N.c_norm
    have hzz : H.B N.F.z N.F.z ≠ 0 := by
      rw [_root_.Formalism.HermitianLatticeCounting.P.pairing_lastVector_lastVector]
      exact neg_ne_zero.2 N.F.hT
    have hz' : N.F'.z = N.c • N.F.z :=
      N.same (Fin.last r) N.j_le
    have hjr : N.j ≤ r + 1 := N.j_le.trans (Nat.le_succ r)
    have hDl' : _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F' N.F N.j hjr
        ≠ 0 := by
      rw [_root_.Formalism.HermitianLatticeCounting.P.Dl_swap]
      exact star_ne_zero.2 hDl
    set p2 : V := ∑ a ∈ Finset.univ.filter (fun a : Fin r => N.j ≤ a.val),
      star (H.B (N.F.e a.castSucc) v) • N.ist a with hp2
    set s : K := star (H.B N.F.z v / H.B N.F.z
      N.F.z) with hs
    have hp2I : p2 ∈ N.Ist := by
      unfold _root_.GlobalTheory.DegCnt.NF.Ist
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩)
    have hi : ∀ b : Fin r, N.j ≤ b.val →
        H.B (N.F.e b.castSucc) (v - p2 - s • N.F.z) = 0 := by
      intro b hb
      rw [map_sub, map_sub, map_smulₛₗ, _root_.Formalism.HermitianLatticeCounting.P.pairing_isotropicSpan_lastVector _ (_root_.Formalism.HermitianLatticeCounting.P.e_mem_X _ b), smul_zero, sub_zero, hp2, map_sum,
        Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)]
      · rw [map_smulₛₗ, N.ist_e _ _ hb, if_pos rfl, starRingEnd_apply,
          star_star, smul_eq_mul, mul_one, sub_self]
      · intro a ha hab
        rw [map_smulₛₗ, N.ist_e _ _ (Finset.mem_filter.1 ha).2,
          if_neg (fun h => hab h.symm), smul_zero]
    have hii : H.B N.F.z (v - p2 - s • N.F.z) = 0 := by
      rw [map_sub, map_sub, map_smulₛₗ, hp2, map_sum]
      have h0 : ∀ a ∈ Finset.univ.filter (fun a : Fin r => N.j ≤ a.val),
          H.B N.F.z (star (H.B (N.F.e a.castSucc) v) •
            N.ist a) = 0 := by
        intro a ha
        rw [map_smulₛₗ, N.normalForm_dual_orthogonal_last a (Finset.mem_filter.1 ha).2, smul_zero]
      rw [Finset.sum_eq_zero h0, hs, starRingEnd_apply, star_star, smul_eq_mul,
        div_mul_cancel₀ _ hzz]
      simp
    obtain ⟨p1, hp1, hp1e⟩ := _root_.Formalism.HermitianLatticeCounting.P.Dl_solveL N.F' N.F
      N.j_le hDl'
      (fun b => H.B (v - p2 - s • N.F.z)
        (N.F.e (Fin.castLE hjr b)))
    have hp1X : p1 ∈ N.F'.X := _root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _ hp1
    have hw : ∀ a : Fin (r + 1),
        H.B (N.F.e a) (v - p2 - s • N.F.z - p1) = 0 := by
      intro a
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · by_cases hb : b.val < N.j
        · apply _root_.Formalism.HermitianLatticeCounting.P.B_swap0
          have h1 := hp1e ⟨b.val, hb⟩
          have hcast : Fin.castLE hjr (⟨b.val, hb⟩ : Fin N.j) = b.castSucc :=
            Fin.ext rfl
          simp only [hcast] at h1
          rw [LinearMap.map_sub, LinearMap.sub_apply, h1, sub_self]
        · rw [map_sub, hi b (not_lt.1 hb), hbII b (not_lt.1 hb) p1 hp1X, sub_zero]
      · have h2 : H.B N.F.z p1 = 0 := by
          have h3 := _root_.Formalism.HermitianLatticeCounting.P.z_X N.F' hp1X
          rw [hz', map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
          exact (mul_eq_zero.1 h3).resolve_left hc0
        exact (by rw [map_sub, hii, h2, sub_zero] :
          H.B N.F.z (v - p2 - s • N.F.z - p1) = 0)
    obtain ⟨x, hxX, hx⟩ := hF8 _ hw
    have hrest := hL3 _ hx
    have hP : x + p1 + s • N.F.z + p2 ∈ N.Pi := by
      rw [hPi]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.add_mem _
        (_root_.Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left _ _ hxX) (_root_.Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_right _ _ hp1X)) (Submodule.smul_mem _ _ (_root_.Formalism.HermitianLatticeCounting.P.lastVector_mem_jointSpan_left _ _))))
        (Submodule.mem_sup_right hp2I)
    have hrest' : v - p2 - s • N.F.z - p1 - x ∈
        N.Wt ⊔ N.Pi := by
      have hle : _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ≤
          N.Pi := by
        intro y hy
        rw [hPi]
        unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hy
        exact Submodule.mem_sup_left (_root_.Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left _ _ (Submodule.mem_inf.1 hy).1)
      exact sup_le_sup_left hle _ hrest
    have hv : v = (v - p2 - s • N.F.z - p1 - x) +
        (x + p1 + s • N.F.z + p2) := by abel
    rw [hv]
    exact Submodule.add_mem _ hrest' (Submodule.mem_sup_right hP)
end _root_.GlobalTheory.DegCnt.NFGeom
end GlobalTheory.DegCnt.NFGeom
