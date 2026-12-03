-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.UnimodularLocalization.exists_unimod_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:55.094428+00:00
-- url     : https://prove2.me/submissions/820e0356-4190-48c3-89f2-23e80fb33f1e

import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_73.hex_48.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LamGEqOneOfOrtho
import Definitions.hex_fc.hex_63.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountLocF
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Theorems.hex_9b.hex_82.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_nondegenerate
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_ac.hex_a5.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_dual
import Theorems.hex_d3.hex_af.Thm_Formalism_HermitianLatticesTheory_locBasic
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_3d.hex_a8.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_form_smul_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
theorem _root_.solution (hs : h.IsSymm) (hd : IsTotPosDef h) {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hU : Formalism.HermitianLatticesTheory.IsUnimodularAt h P L) {x₀ : V}
    (hx : h x₀ x₀ ∈ (1 : Submodule (𝓞 K) K)) :
    ∃ B : Submodule (𝓞 K) V, Submodule.IsLattice K B ∧ Formalism.HermitianLatticesTheory.IsIntegralLat h B ∧
      Formalism.HermitianLatticesTheory.IsUnimodularAt h P B ∧ x₀ ∈ B := by
  obtain ⟨hanti, hbi, hsup, hint, -⟩ := Formalism.HermitianLatticesTheory.dualBasic (𝓞 K) K V h hs Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  have DL := Formalism.HermitianLatticesTheory.dualLattice (𝓞 K) K V h hs (nondegenerate hd) Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨hloc, -⟩ := Formalism.HermitianLatticesTheory.locBasic (𝓞 K) K V Formalism.HermitianLatticesTheory.genusCovol_hinj
  set X : Submodule (𝓞 K) V := Submodule.span (𝓞 K) {x₀} with hX
  have hxX : x₀ ∈ X := Submodule.mem_span_singleton_self x₀
  have hXX : X ≤ Formalism.HermitianLatticesTheory.dual h X := by
    intro y hy
    rw [Formalism.HermitianLatticesTheory.isomAct_mem_dual]
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LocalizedFibreSets.form_smul_smul]
    exact Submodule.smul_mem _ _ hx
  have hLd : L ≤ Formalism.HermitianLatticesTheory.dual h L := (hint L).mp hLi
  set B : Submodule (𝓞 K) V := (L ⊓ Formalism.HermitianLatticesTheory.dual h X) ⊔ X with hB
  have hBfg : B.FG := (hL.fg.of_le inf_le_left).sup (Submodule.fg_span_singleton x₀)
  have hBl : Submodule.IsLattice K B := by
    refine ⟨hBfg, ?_⟩
    rw [eq_top_iff, ← hL.span_eq_top, Submodule.span_le]
    intro v hv
    obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (h x₀ v)
    have hb0 : algebraMap (𝓞 K) K b ≠ 0 := by
      rw [map_ne_zero_iff _ Formalism.HermitianLatticesTheory.genusCovol_hinj]
      exact nonZeroDivisors.ne_zero hb
    have h1 : b • v ∈ B := by
      apply Submodule.mem_sup_left
      refine ⟨L.smul_mem b hv, ?_⟩
      change b • v ∈ Formalism.HermitianLatticesTheory.dual h X
      rw [Formalism.HermitianLatticesTheory.isomAct_mem_dual]
      intro z hz
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [LocalizedFibreSets.form_smul_smul, mul_smul]
      apply Submodule.smul_mem
      rw [← e, Algebra.smul_def, mul_div_cancel₀ _ hb0]
      exact Submodule.mem_one.mpr ⟨a, rfl⟩
    have h2 : (algebraMap (𝓞 K) K b)⁻¹ • (b • v) ∈ Submodule.span K (B : Set V) :=
      Submodule.smul_mem _ _ (Submodule.subset_span h1)
    rwa [← algebraMap_smul K b v, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h2
  have lat2 : Submodule.IsLattice K (Formalism.HermitianLatticesTheory.dual h L ⊔ X) := by
    refine ⟨(DL L hL).1.fg.sup (Submodule.fg_span_singleton x₀), ?_⟩
    rw [eq_top_iff, ← (DL L hL).1.span_eq_top]
    exact Submodule.span_mono (show Formalism.HermitianLatticesTheory.dual h L ≤ Formalism.HermitianLatticesTheory.dual h L ⊔ X from le_sup_left)
  have e1 : L ⊓ Formalism.HermitianLatticesTheory.dual h X = Formalism.HermitianLatticesTheory.dual h (Formalism.HermitianLatticesTheory.dual h L ⊔ X) := by
    rw [hsup, (DL L hL).2.1]
  have e2 : Formalism.HermitianLatticesTheory.dual h (L ⊓ Formalism.HermitianLatticesTheory.dual h X) = Formalism.HermitianLatticesTheory.dual h L ⊔ X := by
    rw [e1, (DL _ lat2).2.1]
  have e3 : Formalism.HermitianLatticesTheory.dual h B = (Formalism.HermitianLatticesTheory.dual h L ⊔ X) ⊓ Formalism.HermitianLatticesTheory.dual h X := by
    rw [hB, hsup, e2]
  refine ⟨B, hBl, ?_, ?_, Submodule.mem_sup_right hxX⟩
  · rw [hint, e3]
    refine sup_le (le_inf (inf_le_left.trans (hLd.trans le_sup_left)) inf_le_right)
      (le_inf le_sup_right hXX)
  · have LDB := (Formalism.HermitianLatticesTheory.locDual (𝓞 K) K V h hs Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range B hBfg).1 P hP
    have LDL := (Formalism.HermitianLatticesTheory.locDual (𝓞 K) K V h hs Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range L hL.fg).1 P hP
    have e4 : Formalism.HermitianLatticesTheory.loc (K := K) P (Formalism.HermitianLatticesTheory.dual h L) = Formalism.HermitianLatticesTheory.loc (K := K) P L := by
      rw [LDL.1, ← LDL.2]
      exact hU
    unfold Formalism.HermitianLatticesTheory.IsUnimodularAt
    rw [LDB.2, ← LDB.1, e3, (hloc P hP _ _).2.2.2.1, (hloc P hP _ _).2.2.2.2, e4, hB,
      (hloc P hP _ _).2.2.2.2, (hloc P hP _ _).2.2.2.1, sup_comm, sup_inf_assoc_of_le, sup_comm]
    exact (hloc P hP _ _).2.1 hXX
end Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
