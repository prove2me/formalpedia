-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:27:45.725088+00:00
-- url     : https://prove2.me/submissions/cff37306-4294-4313-9735-a38a18841f3a

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_f4.hex_23.Thm_GlobalTheory_Mass_Hyperplane_exists_move
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_Mass_Hyperplane_cj_coe
import Theorems.hex_65.hex_da.Thm_GlobalTheory_Mass_Hyperplane_exists_idem
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_Mass_Hyperplane_star_mem_locR
import Theorems.hex_69.hex_7b.Thm_GlobalTheory_Mass_Hyperplane_mul_mem_locId
import Theorems.hex_47.hex_65.Thm_GlobalTheory_Mass_Hyperplane_inv_mem_locR
import Theorems.hex_88.hex_2b.Thm_GlobalTheory_Mass_Hyperplane_coe_mem_locId
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_Mass_Hyperplane_smul_mem_loc
import Theorems.hex_e4.hex_03.Thm_GlobalTheory_Mass_Hyperplane_mem_dualAt
import Theorems.hex_c7.hex_32.Thm_GlobalTheory_Mass_Hyperplane_exists_vec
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (M : Submodule (𝓞 K) V), Submodule.IsLattice K M → ∀ P : Ideal (𝓞 K), P.IsMaximal → conjIdeal (K := K) P ≠ P → IsUnimodularAt h P M → ∀ L L' : Submodule (𝓞 K) V, L ≤ M → L' ≤ M → Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P)) → Nonempty ((↥M ⧸ L'.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P)) → ∃ g ∈ isom h, gmap g (loc (K := K) P M) = loc (K := K) P M ∧ gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  intro K V _ _ _ _ _ _ _ _ h _ hsy hn M hM P hP hc hU L L' hL hL' ⟨φ⟩ ⟨φ'⟩
  have hs : ∀ x y, star (h x y) = h y x := fun x y => hsy.eq x y
  have hp := hP.isPrime
  obtain ⟨u, hu, ⟨w₁, hw₁, k₁⟩, hLu⟩ := exists_vec h hs hn hM hp hU hL φ
  obtain ⟨u', hu', ⟨w₂, hw₂, k₂⟩, hLu'⟩ := exists_vec h hs hn hM hp hU hL' φ'
  obtain ⟨w, hw, h1, h2⟩ : ∃ w ∈ loc (K := K) P M, h u w ∉ locId P ∧ h u' w ∉ locId P := by
    by_cases a : h u' w₁ ∈ locId P
    · by_cases b : h u w₂ ∈ locId P
      · refine ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, fun H => k₁ ?_, fun H => k₂ ?_⟩
        · rw [map_add] at H
          simpa using Submodule.sub_mem _ H b
        · rw [map_add] at H
          simpa using Submodule.sub_mem _ H a
      · exact ⟨w₂, hw₂, b, k₂⟩
    · exact ⟨w₁, hw₁, k₁, a⟩
  obtain ⟨e, he, he'⟩ := exists_idem hP hc
  obtain ⟨g, hg, g1, g2, g3⟩ := exists_move h hs (locRing P) (locId P).toAddSubgroup
    (loc (K := K) P M).toAddSubgroup (fun a ha => star_mem_locR hp ha) (fun a ha x hx => mul_mem_locId ha hx)
    (fun a ha => inv_mem_locR hp ha) (algebraMap _ K e) (mem_locR.2 ⟨1, Submonoid.one_mem _, e, by simp⟩)
    ((coe_mem_locId hp).2 he) (by
      have := (coe_mem_locId hp).2 he'
      rwa [map_sub, map_one, cj_coe] at this)
    (fun a ha x hx => smul_mem_loc ha hx) (fun x hx y hy => by
      have : y ∈ dualAt h P (loc (K := K) P M) := by rw [hU]; exact hy
      exact (mem_dualAt h).1 this x hx) u u' w hu hu' hw h1 h2
  refine ⟨g, hg, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact g1 y hy
    · exact fun hx => ⟨g.symm x, g2 x hx, g.apply_symm_apply x⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, b⟩ := (hLu y).1 hy
      refine (hLu' _).2 ⟨g1 y a, ?_⟩
      have := Submodule.add_mem (locId P) (g3 y a) b
      simpa using this
    · intro hx
      obtain ⟨a, b⟩ := (hLu' x).1 hx
      refine ⟨g.symm x, (hLu _).2 ⟨g2 x a, ?_⟩, g.apply_symm_apply x⟩
      have := Submodule.sub_mem (locId P) b (g3 _ (g2 x a))
      simpa using this
end GlobalTheory.Mass.Hyperplane
