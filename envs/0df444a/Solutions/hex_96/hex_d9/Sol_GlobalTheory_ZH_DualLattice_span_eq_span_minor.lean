-- Prove2me | solution 1 for GlobalTheory.ZH.DualLattice.span_eq_span_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:04.099798+00:00
-- url     : https://prove2.me/submissions/e71f5feb-2c20-4388-b1a8-ad00f17d2656

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
variable [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
variable [DecidableEq J]
namespace GlobalTheory.ZH.DualLattice
namespace _root_.GlobalTheory.ZH.DualLattice
theorem _root_.solution {n : ℕ} (g : Fin n → J → Ω) (k : J → Fin n)
    (h0 : (Matrix.of fun i j => g (k i) j).det ≠ 0)
    (hd : ∀ l : J → Fin n, (Matrix.of fun i j => g (l i) j).det /
      (Matrix.of fun i j => g (k i) j).det ∈ S)
    {s t : Ω} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s / t ∈ S) (hts : t / s ∈ S) :
    Submodule.span S (Set.range fun m j => g m j / s) =
      Submodule.span S (Set.range (t⁻¹ • Matrix.of fun i j => g (k i) j : Matrix J J Ω)) := by
  set G : Matrix J J Ω := Matrix.of fun i j => g (k i) j with hG
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, _root_.GlobalTheory.ZH.DualLattice.mem_span_rows]
    refine ⟨(t / s) • G.det⁻¹ • Gᵀ.cramer (g m), fun i => ?_, ?_⟩
    · have hc : Gᵀ.cramer (g m) i =
          (Matrix.of fun i' j => g (Function.update k i m i') j).det := by
        rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose]
        congr 1
        ext i' j
        by_cases hi : i' = i
        · subst hi
          simp [Matrix.updateRow_apply]
        · simp [Matrix.updateRow_apply, Function.update_apply, hi, hG]
      have hmem := mul_mem hts (hd (Function.update k i m))
      simp only [Pi.smul_apply, smul_eq_mul, hc]
      convert hmem using 1
      rw [div_eq_mul_inv _ G.det]
      ring
    · rw [Matrix.smul_vecMul, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose,
        Matrix.mulVec_cramer, Matrix.det_transpose]
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : (t⁻¹ • G) i = (s / t) • (fun j => g (k i) j / s) := by
      ext j
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hG, Matrix.of_apply]
      field_simp
    rw [SetLike.mem_coe, hrow]
    have hmem := Submodule.smul_mem (Submodule.span S (Set.range fun m j => g m j / s))
      (⟨s / t, hst⟩ : S) (Submodule.subset_span ⟨k i, rfl⟩)
    rwa [Subalgebra.smul_def] at hmem
end _root_.GlobalTheory.ZH.DualLattice
end GlobalTheory.ZH.DualLattice
