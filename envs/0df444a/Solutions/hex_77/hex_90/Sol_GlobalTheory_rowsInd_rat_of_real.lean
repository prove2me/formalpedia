-- Prove2me | solution 1 for GlobalTheory.rowsInd_rat_of_real
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:20:32.246559+00:00
-- url     : https://prove2.me/submissions/5937a14a-32ac-40e1-aaa8-f7def52580ea

import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependent
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
theorem _root_.solution : ∀ (g r r₀ : ℕ) (lam : Fin r → Fin g → ℂ) (u : Fin r₀ → Fin g → ℂ) (A : Fin r₀ → Fin r → ℤ), LinearIndependent ℝ u → (∀ i, u i = ∑ m, A i m • lam m) → LinearIndependent ℚ (fun i j => (A i j : ℚ)) := by
  intro g r r₀ lam u A hu hA
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc i
  have hc' : ∀ m, ∑ i, c i * (A i m : ℚ) = 0 := fun m => by
    have := congrFun hc m
    simpa [Finset.sum_apply] using this
  have key : ∑ i, ((c i : ℝ)) • u i = 0 := by
    ext j
    simp only [hA, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.smul_sum, zsmul_eq_mul,
      Complex.real_smul, Pi.mul_apply, Pi.intCast_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h1 : ∑ i, (((c i : ℝ)) : ℂ) * ((A i m : ℂ) * lam m j) =
        ((((∑ i, c i * (A i m : ℚ) : ℚ)) : ℝ) : ℂ) * lam m j := by
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hc' m]; simp
  have := hu _ key i
  exact_mod_cast this
