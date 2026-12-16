-- Prove2me | solution 1 for GlobalTheory.LineSummand.tmul_eq_zero_of_mem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:24:35.546977+00:00
-- url     : https://prove2.me/submissions/bfddd282-3ab1-4836-a800-c1718bbcacfb

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]
theorem _root_.solution {x : X} (hx : x ∈ (Ideal.span {(p : O)} • ⊤ : Submodule O X)) (c : k) :
    c ⊗ₜ[ℤ] x = 0 := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr n _
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have : (a * (p : O)) • n = (p : ℤ) • (a • n) := by
      rw [mul_comm, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    rw [this, TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
      CharP.cast_eq_zero, zero_mul, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [TensorProduct.tmul_add, hx, hy, add_zero]
