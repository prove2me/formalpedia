-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lamPoly_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:18.874539+00:00
-- url     : https://prove2.me/submissions/b7fda481-9db7-4756-80b5-c75c94293107

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Theorems.hex_b9.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_add_left
import Theorems.hex_f6.hex_d5.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_add_right
import Theorems.hex_f1.hex_03.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_smul_left
import Theorems.hex_b1.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_smul_right
import Theorems.hex_ae.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_zero_left
import Theorems.hex_ec.hex_9c.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_zero_right
import Theorems.hex_52.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_prod
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {S : Type} [Fintype S] {k n : ℕ}
variable (T : MvPolynomial (S × (Bool × (Fin k × Fin n))) K →ₗ[K] MvPolynomial (S × (Fin k × Fin n)) K)
variable (L : S → MvPolynomial (Bool × (Fin k × Fin n)) K →ₗ[K] MvPolynomial (Fin k × Fin n) K)
  (hT : ∀ Q : S → MvPolynomial (Bool × (Fin k × Fin n)) K,
    T (∏ s, rename (fun x => (s, x)) (Q s)) = ∏ s, blockEmb K s (L s (Q s)))
include hT
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {A : Type} [CommRing A] [Algebra A K] (Mv Mt Mr : S → Submodule A (MvPolynomial (Fin k × Fin n) K))
    (h : ∀ s, ∀ v ∈ Mv s, ∀ t ∈ Mt s, L s (blockEmb K true v * blockEmb K false t) ∈ Mr s) :
    ∀ V ∈ tensorLat A K Mv, ∀ W ∈ tensorLat A K Mt, lamPoly T V W ∈ tensorLat A K Mr := by
  intro V hV W hW
  induction hV using Submodule.span_induction with
  | mem V hV0 =>
    induction hW using Submodule.span_induction with
    | mem W hW0 =>
      obtain ⟨F, hF, rfl⟩ := hV0
      obtain ⟨G, hG, rfl⟩ := hW0
      rw [lamPoly_prod T L hT]
      exact Submodule.subset_span ⟨fun s => L s (blockEmb K true (F s) * blockEmb K false (G s)),
        fun s => h s _ (hF s) _ (hG s), rfl⟩
    | zero => rw [lamPoly_zero_right]; exact Submodule.zero_mem _
    | add W W' _ _ h1 h2 => rw [lamPoly_add_right]; exact Submodule.add_mem _ h1 h2
    | smul a W _ h1 =>
      rw [← algebraMap_smul K a W, lamPoly_smul_right, algebraMap_smul]
      exact Submodule.smul_mem _ a h1
  | zero => rw [lamPoly_zero_left]; exact Submodule.zero_mem _
  | add V V' _ _ h1 h2 => rw [lamPoly_add_left]; exact Submodule.add_mem _ h1 h2
  | smul a V _ h1 =>
    rw [← algebraMap_smul K a V, lamPoly_smul_left, algebraMap_smul]
    exact Submodule.smul_mem _ a h1
end Formalism.MainNotions.flipOneThree.Pf
