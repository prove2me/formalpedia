-- Prove2me | solution 1 for Formalism.MainNotions.N.K.pi_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:39:21.956+00:00
-- url     : https://prove2.me/submissions/80d4a9d9-a89a-43f9-8137-3b26a270d83a

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_f5.hex_62.Thm_Formalism_MainNotions_N_K_piM_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n] {T' G : Type} [CommRing T'] [Algebra T' A] [Group G]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (ρ : A →ₐ[O] Matrix n n O) (hs : Function.Surjective ρ) (e₁ : A) (v w : n → O)
    (hvw : ∀ i j, ρ e₁ i j = v i * w j) (hwv : ∑ j, w j * v j = 1) : Function.Surjective (piM ρ e₁ w) := by
  intro t
  obtain ⟨b', hb'⟩ := hs (Matrix.vecMulVec v t)
  refine ⟨⟨e₁ * b', b', rfl⟩, ?_⟩
  rw [piM_apply]
  show Matrix.vecMul w (ρ (e₁ * b')) = t
  rw [map_mul, ← Matrix.vecMul_vecMul, hb']
  have h1 : Matrix.vecMul w (ρ e₁) = w := by
    funext j
    simp only [Matrix.vecMul, dotProduct, hvw, ← mul_assoc]
    rw [← Finset.sum_mul, hwv, one_mul]
  rw [h1]
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, ← mul_assoc]
  rw [← Finset.sum_mul, hwv, one_mul]
end Formalism.MainNotions.N.K
