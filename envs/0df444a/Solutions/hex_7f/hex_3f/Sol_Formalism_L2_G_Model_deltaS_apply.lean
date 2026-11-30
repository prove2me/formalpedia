-- Prove2me | solution 1 for Formalism.L2.G.Model.deltaS_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:32.59283+00:00
-- url     : https://prove2.me/submissions/149119d5-71cf-4b46-ab85-bda36e405ff6

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [Field K'] [Algebra R' K']
  (φ : R →+* R') (φK : K →+* K') (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
  {V V' : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K' V'] [Module R' V'] [IsScalarTower R' K' V']
  (ν : V →ₛₗ[φK] V') {I : Type} [Fintype I] (x : Module.Basis I K V) (x' : Module.Basis I K' V')
  (hx : ∀ i, x' i = ν (x i))
include hx
namespace Formalism.L2.G.Model
theorem _root_.solution (G : Module.Dual K V) (F : V) : deltaS φK x x' G (ν F) = φK (G F) := by
  have h1 : ν F = ∑ i, φK (x.repr F i) • x' i := by
    conv_lhs => rw [← x.sum_repr F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, hx]
  have h2 : G F = ∑ i, x.repr F i * G (x i) := by
    conv_lhs => rw [← x.sum_repr F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [h1, h2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  congr 1
  exact Module.Basis.constr_basis x' K' _ i
end Formalism.L2.G.Model
