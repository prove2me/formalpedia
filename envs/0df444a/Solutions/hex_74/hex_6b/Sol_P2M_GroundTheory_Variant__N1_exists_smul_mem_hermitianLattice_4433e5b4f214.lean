-- Prove2me | solution 1 for P2M_GroundTheory_Variant__N1_exists_smul_mem_hermitianLattice_4433e5b4f214
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:27:30.720471+00:00
-- url     : https://prove2.me/submissions/8ca3f95a-3877-4757-82eb-5eab14e02ba4

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
open NumberField
namespace GroundTheory.Variant₂.N1
theorem _root_.solution {K : Type} [Field K] [NumberField K] {i : ℕ}
    (X : GroundTheory.Heights₂.Heights.HermLattice K i) (v : Fin i → K) :
    ∃ (c : NumberField.RingOfIntegers K), c ≠ 0 ∧ c • v ∈ X.lattice := by
  have hv : v ∈ Submodule.span K (X.lattice : Set (Fin i → K)) := by
    rw [X.span_eq]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have h1 : (a * b) • x = b • (a • x) := by rw [mul_comm, mul_smul]
    have h2 : (a * b) • y = a • (b • y) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact X.lattice.add_mem (X.lattice.smul_mem _ hax) (X.lattice.smul_mem _ hby)
  | smul k x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) k
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqK : algebraMap (𝓞 K) K q ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
    refine ⟨q * a, mul_ne_zero hq0 ha, ?_⟩
    have key : (q * a) • ((algebraMap (𝓞 K) K p / algebraMap (𝓞 K) K q) • x) = p • (a • x) := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def (R := 𝓞 K) (A := K), map_mul]
      field_simp
    rw [key]
    exact X.lattice.smul_mem _ hax
end GroundTheory.Variant₂.N1
