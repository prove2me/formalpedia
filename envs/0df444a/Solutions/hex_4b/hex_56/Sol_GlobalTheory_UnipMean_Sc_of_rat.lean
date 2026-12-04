-- Prove2me | solution 1 for GlobalTheory.UnipMean.Sc_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:28.516362+00:00
-- url     : https://prove2.me/submissions/8d288244-f9ea-4711-a65f-f20bf832be23

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_e4.hex_c9.Thm_GlobalTheory_UnipMean_mean_smul
import Theorems.hex_49.hex_a3.Thm_GlobalTheory_UnipMean_theta_frame_periodic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_0f.hex_6a.Thm_GlobalTheory_WeilRat_om_rat_actO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
variable {C : Mx D W.rank s} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)} {g g' : GA D W} {c d : ℂ}
namespace GlobalTheory.UnipMean
theorem _root_.solution (hω : IsWeilDatumO ψ V W χS χT ω) (hcov : IsCovolOne (ratMx D s V.rank) μ 𝓐)
    {C₀ : Matrix (Fin W.rank) (Fin s) D.host.E} (hC : adj (rat C₀) ⬝ (gA W ⬝ rat C₀) = 0) {a : GA D W} (ha : a ∈ GQ W)
    {t t' : D.host.E} (htt : t * t' = 1) (hat : mt W a ⬝ rat C₀ = incA D t • rat C₀) :
    Sc ψ ω (rat C₀) μ 𝓐 a 1 := by
  intro f hf
  have ht' : t' ≠ 0 := right_ne_zero_of_mul_eq_one htt
  have key : ∀ y : Mx D s V.rank, ω (1, a) f (rat C₀ ⬝ y) = f (rat C₀ ⬝ (incA D t' • y)) := fun y => by
    have := GlobalTheory.WeilRat.om_rat_actO D ψ hω.std V W χS χT ω hω 1 (GQ V).one_mem a ha f hf (rat C₀ ⬝ (incA D t' • y))
    have e : actO V W 1 a (rat C₀ ⬝ (incA D t' • y)) = rat C₀ ⬝ y := by
      rw [actO_eq, inv_one, mt_one, Matrix.mul_one, ← Matrix.mul_assoc, hat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← map_mul, htt, map_one, one_smul]
    rwa [e] at this
  unfold meanL
  simp_rw [key]
  rw [one_mul]
  exact mean_smul hcov ht' (fun y => f (rat C₀ ⬝ y)) (theta_frame_periodic hC hf)
end GlobalTheory.UnipMean
