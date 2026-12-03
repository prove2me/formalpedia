-- Prove2me | solution 1 for Formalism.MainNotions.N.K.pi_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:39:21.156965+00:00
-- url     : https://prove2.me/submissions/a5edba0f-45a3-4c87-9f04-be1c38390d29

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_41.hex_ed.Thm_Formalism_MainNotions_N_K_rhoTwo_apply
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
theorem _root_.solution (ρ : A →ₐ[O] Matrix n n O) (r : G →* A) (χ : G →* T'ˣ) (e₁ : A) (ε : G →* Oˣ) (w : n → O) :
    IsEquivMap (firstSummandRep O r χ e₁ ε) (rhoTwo ρ r χ ε) (piM ρ e₁ w) := by
  intro g b
  have hu : ((χ g : T'ˣ) : T') • ((b : A) * r g⁻¹) = (b : A) * uElt r χ g⁻¹ := by
    rw [uElt, map_inv χ, inv_inv, mul_smul_comm]
  rw [rhoTwo_apply, piM_apply, piM_apply]
  show Matrix.vecMul w (ρ (((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((b : A) * r g⁻¹)))) = _
  rw [hu, map_smul, map_mul, Matrix.vecMul_smul]
  funext a
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Formalism.MainNotions.N.K
