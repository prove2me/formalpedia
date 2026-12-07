-- Prove2me | solution 1 for WeakCosmicCensorship.christoffel_symm_slice
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T12:36:00.534392+00:00
-- url     : https://prove2.me/submissions/c32a68b8-b90b-4d29-9d69-f52b25728ce5

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open Filter Topology
open scoped Matrix

namespace WeakCosmicCensorship

lemma pd_congr_nhds (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hfh : f =ᶠ[𝓝 x] h) : pd a f x = pd a h x := by
  simp only [pd]
  rw [hfh.fderiv_eq]

/-- A Lorentzian matrix is symmetric, being congruent to the symmetric Minkowski matrix. -/
lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

/-- The metric of a spacetime is symmetric at each point of its chart. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

/-- The chart Christoffel symbol of a spacetime is symmetric in its lower pair at every point
of the spacetime region. -/
theorem _root_.solution {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr_nhds b x (e d c), pd_congr_nhds c x (e b d),
    pd_congr_nhds d x (e b c)]
  ring

end WeakCosmicCensorship
