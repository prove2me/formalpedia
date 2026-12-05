-- Prove2me | solution 1 for GlobalTheory.deg_map_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:12.987743+00:00
-- url     : https://prove2.me/submissions/0029deb8-cb51-4cd7-ab87-b31b37dfcf1e

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeIsometricEmbeddingEq
import Theorems.hex_e8.hex_42.Thm_ReciprocityTheory_GeometryOfNumbersTheory_arakelovDegree_eq_degreeOfFamily
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
theorem solution (K : Type) [Field K] [NumberField K] (n m : ℕ) (hW : HermFam K (Fin n → K))
    (h : HermFam K (Fin m → K)) (α : (Fin n → K) →ₗ[K] (Fin m → K)) (hα : Function.Injective α)
    (hiso : ∀ σ y z, hW.form σ y z = h.form σ (α y) (α z)) (E : Submodule (𝓞 K) (Fin n → K))
    (hE : E.FG) : deg hW E = deg h (E.map (α.restrictScalars (𝓞 K))) := by
  set β := α.restrictScalars (𝓞 K) with hβ
  have hβinj : Function.Injective β := hα
  obtain ⟨v, hv⟩ := exists_isFrame E hE
  have hv' : IsFrame K (E.map β) (fun i => α (v i)) := by
    refine ⟨fun i => Submodule.mem_map_of_mem (hv.1 i), hv.2.1.map' α (LinearMap.ker_eq_bot.mpr hα), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span K (Set.range v) := hv.2.2 hx
    have : α x ∈ (Submodule.span K (Set.range v)).map α := Submodule.mem_map_of_mem hx'
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hEm : (E.map β).FG := hE.map _
  rw [arakelovDegree_eq_degreeOfFamily hW hE hv, arakelovDegree_eq_degreeOfFamily h hEm hv']
  unfold degreeOfFamily
  have hspan : Submodule.span (𝓞 K) (Set.range (fun i => α (v i))) =
      (Submodule.span (𝓞 K) (Set.range v)).map β := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hidx : ((Submodule.span (𝓞 K) (Set.range (fun i => α (v i)))).toAddSubgroup.relIndex
      (E.map β).toAddSubgroup) =
      (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup := by
    rw [hspan, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hβinj
  have hgram : ∀ σ, h.gram σ (fun i => α (v i)) = hW.gram σ v := by
    intro σ; ext i j; simp [HermFam.gram, hiso]
  rw [hidx]
  simp only [hgram]
