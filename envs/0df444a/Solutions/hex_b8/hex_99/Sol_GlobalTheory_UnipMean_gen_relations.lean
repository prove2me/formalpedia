-- Prove2me | solution 1 for GlobalTheory.UnipMean.gen_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:57.675875+00:00
-- url     : https://prove2.me/submissions/c21faaff-71da-4189-800f-7df0ba6d8740

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
  {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
namespace GlobalTheory.UnipMean
theorem _root_.solution (h : IsDualPair W C C' L B) {x : Mx D W.rank W.rank} (h1 : x ⬝ rat C = 0) (h2 : rat B ⬝ x = 0)
    (h3 : ∀ v : Fin W.rank → D.host.E, B.mulVec v = 0 → ∃ a : Fin s → AE D,
      x.mulVec (fun i => incA D (v i)) = (rat C).mulVec a) :
    x * rat (C * L) = 0 ∧ rat (C' * B) * x = 0 ∧
      x = rat (C * L) * x + x * rat (C' * B) - rat (C * L) * x * rat (C' * B) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show rat (C * L) = rat C ⬝ rat L from rat_mul C L]
    show x ⬝ (rat C ⬝ rat L) = 0
    rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  · rw [show rat (C' * B) = rat C' ⬝ rat B from rat_mul C' B]
    show (rat C' ⬝ rat B) ⬝ x = 0
    rw [Matrix.mul_assoc, h2, Matrix.mul_zero]
  · obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin W.rank) (Fin W.rank) D.host.E, Y = 1 - C' * B := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin W.rank) (Fin W.rank) D.host.E, Z = 1 - C * L := ⟨_, rfl⟩
    have hBY : B * Y = 0 := by
      rw [hY, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.BC', Matrix.one_mul, sub_self]
    have hv : ∀ j, ∃ a : Fin s → AE D, x.mulVec (fun i => incA D (Y i j)) = (rat C).mulVec a := fun j =>
      h3 _ (funext fun i => congrFun (congrFun hBY i) j)
    choose a ha using hv
    obtain ⟨Am, e1⟩ : ∃ Am : Mx D s W.rank, x * rat Y = rat C ⬝ Am := ⟨Matrix.of fun k j => a j k, by
      ext i j
      exact congrFun (ha j) i⟩
    have e2 : rat Z ⬝ rat C = 0 := by
      rw [← rat_mul, hZ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.LC, Matrix.mul_one, sub_self, rat_zero]
    have e3 : rat Z * (x * rat Y) = 0 := by
      rw [e1]
      show rat Z ⬝ (rat C ⬝ Am) = 0
      rw [← Matrix.mul_assoc, e2, Matrix.zero_mul]
    rw [hY, hZ, rat_sub, rat_sub, rat_one] at e3
    generalize rat (C * L) = p at e3 ⊢
    generalize rat (C' * B) = q at e3 ⊢
    have e4 : (1 - p) * (x * (1 - q)) = x - (p * x + x * q - p * x * q) := by noncomm_ring
    exact sub_eq_zero.1 (e4.symm.trans e3)
end GlobalTheory.UnipMean
