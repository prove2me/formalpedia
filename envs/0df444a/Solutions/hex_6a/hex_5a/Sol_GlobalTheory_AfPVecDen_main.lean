-- Prove2me | solution 1 for GlobalTheory.AfPVecDen.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:29:17.479109+00:00
-- url     : https://prove2.me/submissions/34039979-2ed6-4a76-89dd-a2d2d2a0f560

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRationalBoundedDenominators
import Definitions.hex_28.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalIdealFrobeniusProduct
import Theorems.hex_a9.hex_f2.Thm_GlobalTheory_T_compact_rational_bounded_denominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AfPVecDen
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ V] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ V) (Ω : Set (AfP p ⊗[ℚ] V)),
    @IsCompact _ (moduleTopology (AfP p) (AfP p ⊗[ℚ] V)) Ω →
    ∃ M : ℕ, 0 < M ∧ ∀ c : V, (1 : AfP p) ⊗ₜ[ℚ] c ∈ Ω → ∀ i, ∃ (k : ℤ) (e : ℕ),
      b.repr c i * ((M : ℚ) * (p : ℚ) ^ e) = k := by
  intro p _ V _ _ ι _ b Ω hΩ
  letI : TopologicalSpace (AfP p ⊗[ℚ] V) := moduleTopology (AfP p) (AfP p ⊗[ℚ] V)
  haveI : IsModuleTopology (AfP p) (AfP p ⊗[ℚ] V) := ⟨rfl⟩
  let b' := b.baseChange (AfP p)
  have hcont : ∀ i, Continuous (b'.coord i) := fun i =>
    IsModuleTopology.continuous_of_linearMap (b'.coord i)
  have hcpt : ∀ i, IsCompact ((b'.coord i) '' Ω) := fun i => hΩ.image (hcont i)
  choose m hm0 hm using fun i => GlobalTheory.T.compact_rational_bounded_denominators p _ (hcpt i)
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun c hc i => ?_⟩
  have hval : b'.coord i ((1 : AfP p) ⊗ₜ[ℚ] c) = algebraMap ℚ (AfP p) (b.repr c i) := by
    simp only [b', Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  obtain ⟨k, e, hk⟩ := hm i (b.repr c i) (hval ▸ ⟨_, hc, rfl⟩)
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  refine ⟨k * r, e, ?_⟩
  rw [hr]
  push_cast
  rw [← hk]
  ring
