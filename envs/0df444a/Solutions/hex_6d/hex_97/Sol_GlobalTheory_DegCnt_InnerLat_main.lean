-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerLat.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:41:48.234726+00:00
-- url     : https://prove2.me/submissions/d9d4b233-cfa3-4581-a35d-999f96997f3b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitive
import Theorems.hex_b5.hex_1e.Thm_GlobalTheory_DegCnt_InnerLat_exists_mult
import Theorems.hex_80.hex_0a.Thm_GlobalTheory_DegCnt_InnerLat_z_X
import Theorems.hex_9a.hex_7f.Thm_GlobalTheory_DegCnt_InnerLat_inner
import Theorems.hex_a2.hex_ae.Thm_GlobalTheory_DegCnt_InnerLat_mem_line
import Theorems.hex_8a.hex_a2.Thm_GlobalTheory_DegCnt_InnerLat_hermFramePairNormalForm_baseLattice_fg
import Theorems.hex_8e.hex_64.Thm_GlobalTheory_DegCnt_InnerLat_span_hermFramePair_lattice_eq_sup
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_DegCnt_InnerLat_fg_inf
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bc.hex_ef.Thm_Formalism_HermitianLatticeCounting_P_z_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_HermLat_isLatMod_top_bot_iff
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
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
namespace GlobalTheory.DegCnt.InnerLat
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → IsUnimodMod H (latL N.F N.F' Λ) (uPerp N.F N.F') (II N.F N.F') ∧ IsUnimodMod H (latL N.F' N.F Λ) (uPerp N.F N.F') (II N.F N.F') ∧ (∀ t : K, t • N.F.z ∈ latL N.F N.F' Λ ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ (∀ t : K, t • N.F'.z ∈ latL N.F' N.F Λ ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ Submodule.IsLattice K (N.Ref (latL N.F N.F' Λ)) ∧ N.Ref (latL N.F N.F' Λ) ⊓ rs (𝓞 K) (V0 N.F N.F') = N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F') := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ _ hT
  obtain ⟨hNF, hL, hC, -, hWn, hUp, -, -, -, -, -, hPi⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  obtain ⟨-, -, -, -, -, hI, hI', hs, hs'⟩ := hNF
  have hU : IsUnimod H Λ := hT.1.1
  have hΛ := (isLatMod_top_bot_iff Λ).1 hU.1
  have hzW : N.F.z ∈ N.Wn := by
    rw [hWn]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hWU : N.Wn ≤ uPerp N.F N.F' := by rw [hUp]; exact le_sup_left
  have hz : N.F.z ∈ uPerp N.F N.F' := hWU hzW
  have hz' : N.F'.z ∈ uPerp N.F N.F' := by
    show N.F'.e (Fin.last r) ∈ _
    rw [N.same _ (by simpa using N.j_le)]
    exact Submodule.smul_mem _ _ hz
  have hZ : Submodule.span K {N.F.z, N.F'.z} ≤ uPerp N.F N.F' := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | rfl)
    exacts [hz, hz']
  obtain ⟨a1, a2⟩ := inner N.F hU hT.1.2.1.2 le_sup_left hz hZ hI inf_le_left hs
  obtain ⟨b1, b2⟩ := inner N.F' hU hT.1.2.2.2 le_sup_right hz' hZ hI' inf_le_right hs'
  have hsw : latL N.F' N.F Λ = rs (𝓞 K) (perp H (N.F.X ⊔ N.F'.X)) ⊓ (Λ ⊔ rs (𝓞 K) N.F'.X) := by
    rw [latL, uPerp, sup_comm N.F'.X]
  have hzV : N.F.z ∈ V0 N.F N.F' := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hdec : ∀ x ∈ N.Wn, ∃ w ∈ N.Wt, ∃ t : K, x = w + t • N.F.z := by
    intro x hx
    rw [hWn] at hx
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨w, hw, t, rfl⟩
  refine ⟨a1, hsw ▸ b1, a2, hsw ▸ b2, ⟨(hermFramePairNormalForm_baseLattice_fg N).sup (fg_inf a1.1 fun x hx hxI => ?_), ?_⟩, ?_⟩
  · obtain ⟨w, hw, t, rfl⟩ := hdec x hx
    have h1 := z_X N.F _ hxI.1
    rw [map_add, hL.1 w hw _ hzV, zero_add, LinearMap.map_smulₛₗ, show H.B N.F.z N.F.z = -N.F.T from N.F.zz,
      smul_eq_mul, mul_eq_zero, neg_eq_zero, map_eq_zero] at h1
    have ht : t = 0 := h1.resolve_right N.F.hT
    subst ht
    rw [zero_smul, add_zero] at hxI ⊢
    exact (Submodule.mem_bot K).1 (hL.2.1 ▸ ⟨hw, hxI⟩)
  · rw [eq_top_iff, ← hC.sup_eq_top]
    refine sup_le (fun w hw => ?_) ?_
    · obtain ⟨c, hc, h⟩ := exists_mult hΛ w
      have hwn : c • w ∈ N.Wn := by rw [hWn]; exact Submodule.mem_sup_left (N.Wt.smul_mem c hw)
      rw [← Submodule.smul_mem_iff _ hc]
      exact Submodule.subset_span (Submodule.mem_sup_right ⟨⟨hWU hwn, Submodule.mem_sup_left h⟩, hwn⟩)
    · rw [hPi, ← span_hermFramePair_lattice_eq_sup]
      exact Submodule.span_mono (le_sup_left : N.P0 ≤ N.Ref _)
  · refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
    rintro x ⟨hx, hxV⟩
    refine ⟨?_, hxV⟩
    obtain ⟨p, hp, l, ⟨hl, hlW⟩, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨w, hw, t, rfl⟩ := hdec l hlW
    have hVP : V0 N.F N.F' ≤ N.Pi := by rw [hPi]; exact le_sup_left
    have hpP : p ∈ N.Pi := by rw [hPi, ← span_hermFramePair_lattice_eq_sup]; exact Submodule.subset_span hp
    have hwP : w ∈ N.Pi := by
      have := N.Pi.sub_mem (N.Pi.sub_mem (hVP hxV) hpP) (N.Pi.smul_mem t (hVP hzV))
      simpa using this
    have hw0 : w = 0 := (Submodule.mem_bot K).1 (hC.inf_eq_bot ▸ ⟨hw, hwP⟩)
    subst hw0
    rw [zero_add] at hl ⊢
    exact N.P0.add_mem hp (Submodule.mem_sup_left (Submodule.mem_sup_right (mem_line.2 ⟨t, (a2 t).1 hl, rfl⟩)))
end GlobalTheory.DegCnt.InnerLat
