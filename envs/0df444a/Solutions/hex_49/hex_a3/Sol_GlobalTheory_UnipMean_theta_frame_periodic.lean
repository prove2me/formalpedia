-- Prove2me | solution 1 for GlobalTheory.UnipMean.theta_frame_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:45.688209+00:00
-- url     : https://prove2.me/submissions/7a2708af-7b76-49b6-b2f7-22c35c4602ae

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_UnipMean_symplO_frame
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b1.hex_8f.Thm_GlobalTheory_MixModel_ratW_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {C₀ : Matrix (Fin W.rank) (Fin s) D.host.E} (hC : adj (rat C₀) ⬝ (gA W ⬝ rat C₀) = 0)
    {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) :
    ∀ γ ∈ ratMx D s V.rank, ∀ a : Mx D s V.rank, f (rat C₀ ⬝ (γ + a)) = f (rat C₀ ⬝ a) := by
  rintro _ ⟨γ, rfl⟩ a
  have e : rat C₀ ⬝ (((incA D).toAddMonoidHom.mapMatrix γ : Mx D s V.rank) + a) = ratW W V (C₀ * γ) + rat C₀ ⬝ a := by
    rw [Matrix.mul_add, ratW_eq, rat_mul]; rfl
  have h0 : symplOH V W (ratW W V (C₀ * γ)) (rat C₀ ⬝ a) = 0 := by
    unfold symplOH
    rw [ratW_eq, rat_mul, symplO_frame hC, mul_zero]
  rw [e, hf.quasi, h0, neg_zero, AddChar.map_zero_eq_one, one_mul]
end GlobalTheory.UnipMean
