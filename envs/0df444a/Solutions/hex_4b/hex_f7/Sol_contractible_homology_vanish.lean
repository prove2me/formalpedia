-- Prove2me | solution 1 for contractible_homology_vanish
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-29T11:14:44.920118+00:00
-- url     : https://prove2.me/submissions/12b0451c-4386-46a8-8b45-bb5c439762f9

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_67.hex_1d.Def_SP4WeakHomotopy

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

theorem solution (A : TopCat) [ContractibleSpace (A : Type)] :
    ∀ i : ℕ, 0 < i → CategoryTheory.Limits.IsZero (SP4Homology.H i A) := by
  intro i hi
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic (A : Type)
  -- the `i`-th integral singular homology functor
  let F : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
    (singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)
  let P : TopCat.{0} := TopCat.of PUnit
  let p : A ⟶ P := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let s : P ⟶ A := TopCat.ofHom (ContinuousMap.const _ a)
  -- the point has no homology in positive degrees
  have hP : IsZero (F.obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) i
      (ModuleCat.of ℤ ℤ) P (by omega)
  -- homotopy invariance: `𝟙 A ≃ s ∘ p`
  have key : F.map (𝟙 A) = F.map (p ≫ s) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := 𝟙 A) (g := p ≫ s) H (ModuleCat.of ℤ ℤ) i
  change IsZero (F.obj A)
  rw [IsZero.iff_id_eq_zero, ← F.map_id, key, F.map_comp, hP.eq_of_tgt (F.map p) 0]
  simp
