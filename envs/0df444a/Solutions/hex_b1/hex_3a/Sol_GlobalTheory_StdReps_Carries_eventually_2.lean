-- Prove2me | solution 2 for GlobalTheory.StdReps.Carries.eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:29:00.559257+00:00
-- url     : https://prove2.me/submissions/526a3016-4177-47cf-b9d1-21ef1e1f424f

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_d4.hex_a5.Thm_GlobalTheory_StdReps_mulVec_mem
import Theorems.hex_56.hex_73.Thm_GlobalTheory_StdReps_eventually_int
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.StdReps
namespace Carries
theorem _root_.solution [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)}
    {A : Matrix (Fin n) (Fin n) E} (hA : Carries P N A) {g : ℕ → Matrix (Fin n) (Fin n) E}
    (hg : ∀ i j, Tendsto (fun k => abv P (g k i j - A i j)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Carries P N (g k) := by
  let _ : NormedField E := (abv P).toNormedField
  have hAu : IsUnit A.det := Ne.isUnit hA.1
  have t1 : Tendsto g atTop (𝓝 A) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 (hg i j)
  have tdet : Tendsto (fun k => (g k).det) atTop (𝓝 A.det) := ((continuous_id.matrix_det).tendsto _).comp t1
  have hinv : ContinuousAt Inv.inv A :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.1)
  have t2 : Tendsto (fun k => g k * A⁻¹) atTop (𝓝 1) := by
    have := t1.mul_const A⁻¹
    rwa [mul_nonsing_inv _ hAu] at this
  have t3 : Tendsto (fun k => A * (g k)⁻¹) atTop (𝓝 1) := by
    have := (hinv.tendsto.comp t1).const_mul A
    rwa [mul_nonsing_inv _ hAu] at this
  have e2 := eventually_int (P := P) (h := fun k => g k * A⁻¹) fun i j =>
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t2 i) j)
  have e3 := eventually_int (P := P) (h := fun k => A * (g k)⁻¹) fun i j =>
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t3 i) j)
  filter_upwards [e2, e3, tdet.eventually_ne hA.1] with k h2 h3 hd
  refine ⟨hd, fun x => ?_⟩
  rw [← hA.2]
  constructor
  · intro hx
    have := mulVec_mem h3 hx
    rwa [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hd), Matrix.mul_one] at this
  · intro hx
    have := mulVec_mem h2 hx
    rwa [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hAu, Matrix.mul_one] at this
end Carries
end GlobalTheory.StdReps
