-- Prove2me | solution 1 for GlobalTheory.DegCnt.DelScale.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:41:13.651653+00:00
-- url     : https://prove2.me/submissions/00b7b22e-eba8-457f-9f45-0ff1114f1b5b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_DegCnt_DelScale_idx_eq
import Theorems.hex_41.hex_2e.Thm_GlobalTheory_DegCnt_DelScale_gidx_pos
import Theorems.hex_40.hex_fe.Thm_GlobalTheory_DegCnt_DelScale_gidx_disc
import Theorems.hex_b3.hex_4f.Thm_GlobalTheory_DegCnt_DelScale_idx_latIn
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
import Theorems.hex_7e.hex_cb.Thm_GlobalTheory_DegCnt_DelScale_latIn_isLattice
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_HermLat_isIntegralLat_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_18.hex_95.Thm_GlobalTheory_Mass_DiscOrder_idxN_eq_one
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DelScale
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.DelScale
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (M M' : Submodule (𝓞 K) V) (S I : Submodule K V), I ≤ S → (∀ x ∈ S, (∀ y ∈ S, H.B x y = 0) ↔ x ∈ I) → IsLatMod M S I → IsLatMod M' S I → 0 < del H M ∧ 0 < gidx M M' ∧ del H M' = gidx M M' * del H M ∧ (IsIntegralLat H M → 1 ≤ del H M ∧ del H M ^ 2 = idx (dual H M) M) := by
  intro K V _ _ _ _ _ _ _ _ H _ M M' S I hIS hrad hM hM'
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective I.subtype (Submodule.ker_subtype I)
  have hr' : ∀ x (hx : x ∈ I), (r x : V) = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, hx⟩)
  set p : V →ₗ[K] V := LinearMap.id - I.subtype ∘ₗ r with hp
  have hpx : ∀ x, p x = x - r x := fun x => rfl
  set C : Submodule K V := S ⊓ LinearMap.ker r with hCd
  have hCS : C ≤ S := inf_le_left
  have hpC : ∀ x ∈ S, p x ∈ C := fun x hx => ⟨S.sub_mem hx (hIS (r x).2), by
    change r (p x) = 0
    rw [hpx, map_sub, sub_eq_zero]
    exact (Subtype.ext (hr' _ (r x).2)).symm⟩
  have hpI : ∀ x, x - p x ∈ I := fun x => by rw [hpx]; simp
  have hI : ∀ x ∈ I, p x = 0 := fun x hx => by rw [hpx, hr' x hx, sub_self]
  have hC : ∀ x ∈ C, p x = x := fun x hx => by
    have : r x = 0 := hx.2
    rw [hpx, this]; simp
  have o1 : ∀ i ∈ I, ∀ y ∈ S, H.B i y = 0 := fun i hi => (hrad i (hIS hi)).2 hi
  have o2 : ∀ i ∈ I, ∀ y ∈ S, H.B y i = 0 := fun i hi y hy => by rw [← H.herm, o1 i hi y hy, star_zero]
  have o3 : ∀ y ∈ S, ∀ x, H.B y (p x) = H.B y x := fun y hy x => by
    rw [hpx, map_sub, o2 _ (r x).2 y hy, sub_zero]
  set h := hRes H.B.flip C with hh
  have hha : ∀ x y : C, h x y = H.B y x := fun _ _ => rfl
  have hs : h.IsSymm := ⟨fun x y => H.herm y x⟩
  have n0 : ∀ x : C, (∀ y : C, H.B x y = 0) → x = 0 := fun x hx => by
    have : (x : V) ∈ I := (hrad x (hCS x.2)).1 fun y hy => by
      rw [← o3 x (hCS x.2)]; exact hx ⟨_, hpC y hy⟩
    exact Subtype.ext ((hC x x.2).symm.trans (hI x this))
  have hn : h.Nondegenerate := ⟨fun x hx => n0 x fun y => by
    rw [← H.herm, ← hha, hx y, star_zero], fun x hx => n0 x fun y => hx y⟩
  have hd : ∀ {N : Submodule (𝓞 K) V}, IsLatMod N S I → rs (𝓞 K) I ≤ dual H N ∧ dual H N ≤ rs (𝓞 K) S ∧
      latIn C (dual H N) = Formalism.HermitianLatticesTheory.dual h (latIn C N) := by
    intro N hN
    obtain ⟨a, b⟩ := le_of_latMod hN
    refine ⟨fun i hi => ?_, fun y hy => ?_, ?_⟩
    · rw [mem_dual_iff, hN.2]
      exact ⟨hIS hi, fun x hx => by rw [o1 i hi x (b hx)]; exact zero_mem _⟩
    · rw [mem_dual_iff, hN.2] at hy
      exact hy.1
    · ext y
      rw [Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
      change (y : V) ∈ dual H N ↔ _
      rw [mem_dual_iff, hN.2]
      refine ⟨fun hy x hx => hy.2 x hx, fun hy => ⟨hCS y.2, fun x hx => ?_⟩⟩
      rw [← o3 y (hCS y.2)]
      exact hy ⟨p x, hpC x (b hx)⟩ (show p x ∈ N by simpa using N.sub_mem hx (a (hpI x)))
  have dl := Formalism.HermitianLatticesTheory.dualLattice (𝓞 K) K C h hs hn Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨a, b⟩ := le_of_latMod hM
  obtain ⟨a', b'⟩ := le_of_latMod hM'
  obtain ⟨d1, d2, d3⟩ := hd hM
  obtain ⟨d1', d2', d3'⟩ := hd hM'
  have L := latIn_isLattice p hCS hpC hpI hI hC hM
  have L' := latIn_isLattice p hCS hpC hpI hI hC hM'
  have g : ∀ {A B : Submodule (𝓞 K) V}, rs (𝓞 K) I ≤ A → A ≤ rs (𝓞 K) S → rs (𝓞 K) I ≤ B → B ≤ rs (𝓞 K) S →
      gidx A B = gidx (latIn C A) (latIn C B) := fun h1 h2 h3 h4 => by
    rw [gidx, gidx, idx_latIn p hpC hpI h1 h2 h3, idx_latIn p hpC hpI h3 h4 h1]
  have p1 : 0 < gidx (dual H M) M := by
    rw [g d1 d2 a b, d3]; exact gidx_pos (dl _ L).1 L
  have p2 : 0 < gidx M M' := by rw [g a b a' b']; exact gidx_pos L L'
  have p3 : gidx (dual H M') M' = gidx M M' ^ 2 * gidx (dual H M) M := by
    rw [g d1 d2 a b, g d1' d2' a' b', g a b a' b', d3, d3']
    exact gidx_disc h hs hn L L'
  refine ⟨Real.sqrt_pos.2 p1, p2, ?_, fun hi => ?_⟩
  · rw [del, del, p3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p2.le]
  · have hle : M ≤ dual H M := fun y hy => (mem_dual_iff H M y).2
      ⟨Submodule.subset_span hy, fun x hx => (isIntegralLat_iff H M).1 hi y hy x hx⟩
    have e : gidx (dual H M) M = idx (dual H M) M := by
      rw [gidx, idx_eq M, idxN_eq_one.2 hle]; simp
    refine ⟨?_, by rw [del, Real.sq_sqrt p1.le, e]⟩
    rw [e] at p1
    rw [del, e]
    exact Real.one_le_sqrt.2 (by exact_mod_cast p1)
end GlobalTheory.DegCnt.DelScale
