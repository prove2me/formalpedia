-- Prove2me | solution 1 for GlobalTheory.StarIntegralityLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:55.640655+00:00
-- url     : https://prove2.me/submissions/cc574869-3e26-41a2-ac8e-3c1e957c7399

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
import Theorems.hex_f7.hex_60.Thm_GlobalTheory_StarIntegralityLemmas_star_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.StarIntegralityLemmas
theorem solution : ∀ {K : Type} [inst : Field K] [NumberField K] [inst_2 : StarRing K] {d : ℕ}
    (h : (Fin d → K) →ₗ⋆[K] (Fin d → K) →ₗ[K] K)
    (T : Submodule (NumberField.RingOfIntegers K) (Fin d → K)), Submodule.FG T →
    ∀ (x : Fin d → K), ∃ (s : NumberField.RingOfIntegers K),
      s ≠ (0 : NumberField.RingOfIntegers K) ∧ s • x ∈ Formalism.HermitianLatticesTheory.dual h T := by
  intro K _ _ _ d h T hT x
  classical
  obtain ⟨S, rfl⟩ := hT
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
    (S.image fun v => h v x)
  refine ⟨(b : 𝓞 K), nonZeroDivisors.coe_ne_zero b, ?_⟩
  have key : ∀ y : Fin d → K, h y ((b : 𝓞 K) • x) = algebraMap (𝓞 K) K (b : 𝓞 K) * h y x := by
    intro y
    rw [← algebraMap_smul K (b : 𝓞 K) x, map_smul, smul_eq_mul]
  unfold Formalism.HermitianLatticesTheory.dual Formalism.E.hdual
  simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, hc⟩ := hb (h v x) (Finset.mem_image_of_mem _ hv)
    rw [key, Submodule.mem_one]
    refine ⟨c, ?_⟩
    rw [hc, Algebra.smul_def]
  | zero => simp
  | add u w _ _ hu hw =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hu hw
  | smul r u _ hu =>
    obtain ⟨r', hr'⟩ := star_int r
    rw [← algebraMap_smul K r u, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hu
    rw [Submodule.mem_one]
    refine ⟨r' * c, ?_⟩
    rw [map_mul, hc]
    simp [hr']
