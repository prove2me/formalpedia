-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerLat.inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:25:14.647802+00:00
-- url     : https://prove2.me/submissions/3ad6a1eb-cd77-4cdc-b115-d1e4b03b72e1

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitive
import Theorems.hex_97.hex_f9.Thm_GlobalTheory_DegCnt_InnerLat_unimod_transfer
import Theorems.hex_02.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_e_mem_X
import Theorems.hex_11.hex_36.Thm_GlobalTheory_DegCnt_InnerLat_X_iso
import Theorems.hex_80.hex_0a.Thm_GlobalTheory_DegCnt_InnerLat_z_X
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_bc.hex_ef.Thm_Formalism_HermitianLatticeCounting_P_z_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerLat
open GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.InnerLat
theorem _root_.solution [FiniteDimensional K V] (F : FlagD H r) {Λ : Submodule (𝓞 K) V} (hU : IsUnimod H Λ)
    (hlead : lead F Λ (Fin.last r) = 1) {S Z I : Submodule K V} (hXS : F.X ≤ S) (hz : F.z ∈ perp H S)
    (hZ : ∀ z ∈ Z, z ∈ perp H S)
    (hI : ∀ x ∈ F.X, (∀ w ∈ S ⊔ Z, H.B w x = 0) ↔ x ∈ I) (hIX : I ≤ F.X)
    (hs : ∀ w : V, (∀ a : Fin (r + 1), H.B (F.e a) w = 0) → ∃ x ∈ F.X, ∀ v ∈ S ⊔ Z, H.B v (w - x) = 0) :
    IsUnimodMod H (rs (𝓞 K) (perp H S) ⊓ (Λ ⊔ rs (𝓞 K) F.X)) (perp H S) I ∧
      ∀ t : K, t • F.z ∈ rs (𝓞 K) (perp H S) ⊓ (Λ ⊔ rs (𝓞 K) F.X) ↔ t ∈ (1 : Submodule (𝓞 K) K) := by
  refine ⟨unimod_transfer H hU (X_iso F) (fun y hy => ?_) (fun w hw => ?_) ?_, fun t => ?_⟩
  · rw [mem_perp_iff] at hy ⊢
    exact fun x hx => hy x (hXS hx)
  · rw [mem_perp_iff] at hw
    have hzz : H.B F.z F.z ≠ 0 := by
      rw [show H.B F.z F.z = -F.T from F.zz]
      exact neg_ne_zero.2 F.hT
    obtain ⟨x, hx, h⟩ := hs (w - (H.B w F.z / H.B F.z F.z) • F.z) (fun a => by
      rw [← H.herm, star_eq_zero, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun b => ?_) a
      · show H.B w F.z - _ * H.B F.z F.z = 0
        rw [div_mul_cancel₀ _ hzz, sub_self]
      · rw [hw _ (e_mem_X F b), z_X F _ (e_mem_X F b)]
        simp)
    have h' : w - (H.B w F.z / H.B F.z F.z) • F.z - x ∈ perp H S := by
      rw [mem_perp_iff]
      intro v hv
      rw [← H.herm, h v (Submodule.mem_sup_left hv), star_zero]
    refine Submodule.mem_sup.2 ⟨_, (perp H S).add_mem h' ((perp H S).smul_mem (H.B w F.z / H.B F.z F.z) hz), x, hx,
      by abel⟩
  · ext x
    constructor
    · rintro ⟨hp, hx⟩
      refine (hI x hx).1 fun w hw => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
      have e1 : H.B a x = 0 := by rw [← H.herm, (mem_perp_iff H S x).1 hp a ha, star_zero]
      have e2 : H.B b x = 0 := (mem_perp_iff H S b).1 (hZ b hb) x (hXS hx)
      rw [map_add, LinearMap.add_apply, e1, e2, add_zero]
    · intro hx
      refine ⟨(mem_perp_iff H S x).2 fun v hv => ?_, hIX hx⟩
      rw [← H.herm, (hI x (hIX hx)).2 hx v (Submodule.mem_sup_left hv), star_zero]
  · rw [← hlead]
    exact ⟨fun h => h.2, fun h => ⟨(perp H S).smul_mem t hz, h⟩⟩
end GlobalTheory.DegCnt.InnerLat
