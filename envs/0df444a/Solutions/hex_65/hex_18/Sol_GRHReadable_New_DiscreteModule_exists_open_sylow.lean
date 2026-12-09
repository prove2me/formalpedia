-- Prove2me | solution 1 for GRHReadable.New.DiscreteModule.exists_open_sylow
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-09T21:15:50.458422+00:00
-- url     : https://prove2.me/submissions/0b2151bb-8afe-48ce-bb89-8c144856757d

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CartanMap
attribute [-instance] _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map)

Tools that reduce a statement about finite `l`-power-torsion discrete `G`-modules to simple cases;
they serve the inequality of local duality (`Lib.ClassField.LocalDuality.DualityInequality`) and the
cocycle counts of `Lib.ClassField.GreenbergWiles.CocycleCounts`.

* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion, some additive `τ` has `∑ g τ g⁻¹ = 1`
  over `G ⧸ Q`.
* `New.DiscreteModule.FiniteKilledFixedInj`: the module is finite, killed by `n` and fixed by `Q`,
  and `ρ z - m` is injective on it.
* `New.DiscreteModule.diagonalPermModule`: the functions `Y → A` with the diagonal action of `G`.
* `New.DiscreteModule.devissage_induction`: dévissage to modules killed by `l` and fixed by a normal
  subgroup `P`.
* `New.DiscreteModule.exists_open_sylow`: an open `P ≥ U` of index prime to `l` whose elements have
  an `l`-power power in `U`.
* `New.DiscreteModule.IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`: on the finite
  modules killed by `l` and fixed by `U` with `ρ z - 1` injective, `z` central modulo `U`, a
  function with values in `ℚ≥0` that is multiplicative in short exact sequences is `1` as soon as it
  is `1` on the modules with Higman's property.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module with the discrete topology and a continuous `R`-linear
  action `ρ` of the topological group `G`.

## Relation to the literature

Known result: The Cartan map has finite cokernel. It is stated for multiplicative functions with
nonnegative rational values on finite modules killed by a prime on which one element, central modulo
the level, fixes no nonzero vector, with projectivity read as Higman's property. It is proved using
functions on two parallel affine hyperplanes instead of Brauer characters or Artin induction.
Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the route by
induction from cyclic subgroups in the local Euler characteristic formula, Milne, Arithmetic Duality
Theorems, I 2.10-2.12.
-/

namespace New.DiscreteModule

open _root_.MulAction _root_.Equiv _root_.QuotientGroup _root_.Finset _root_.Equiv.Finset _root_.Finite _root_.Submonoid _root_.Function _root_.commutatorElement _root_.Subgroup _root_.Module.End _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

/-! ### Finite modules, Higman's criterion and function modules -/

/-! ### Dévissage and Sylow subgroups -/

/-- For a prime `l` and `U` open normal in a compact group there is an open subgroup `P ≥ U` of
index prime to `l` each of whose elements `g` has a power `g ^ l ^ k` in `U`. -/
lemma exists_open_sylow_oai (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    [IsTopologicalGroup G] [CompactSpace G] :
    ∃ P : OpenSubgroup G,
      (U : Subgroup G) ≤ P ∧ l.Coprime P.toSubgroup.index ∧ ∀ g ∈ P, ∃ k : ℕ, g ^ l ^ k ∈ U := by
  -- `P` is the preimage in `G` of a Sylow `l`-subgroup `T` of the finite quotient `G ⧸ U`; the
  -- image of `g ∈ P` lies in that `l`-group, so it is killed by a power of `l`.
  obtain ⟨T⟩ : Nonempty (Sylow l (G ⧸ (U : Subgroup G))) := Sylow.nonempty
  let P : Subgroup G := T.toSubgroup.comap (mk' (U : Subgroup G))
  have hU_le : (U : Subgroup G) ≤ P := le_comap_mk' (U : Subgroup G) T.toSubgroup
  refine ⟨⟨P, isOpen_mono hU_le U.toOpenSubgroup.isOpen⟩, hU_le, ?_, fun g hg ↦ ?_⟩
  · simp [P, T.not_dvd_index, T.index_comap, hl.out.coprime_iff_not_dvd]
  · obtain ⟨k, hk⟩ := T.isPGroup' ⟨g, hg⟩
    exact ⟨k, (eq_one_iff _).1 (by simpa [Subtype.ext_iff] using hk)⟩

/-! ### Function modules and multiplicative functions -/

end New.DiscreteModule
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.DiscreteModule.exists_open_sylow_oai := @GRHReadable.New.DiscreteModule.exists_open_sylow_oai
