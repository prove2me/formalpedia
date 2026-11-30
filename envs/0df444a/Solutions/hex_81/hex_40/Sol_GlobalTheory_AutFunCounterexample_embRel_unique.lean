-- Prove2me | solution 1 for GlobalTheory.AutFunCounterexample.embRel_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:34:34.514647+00:00
-- url     : https://prove2.me/submissions/d41cdfcb-f01e-4e08-b515-f337f6ff4e62

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_AutFunCounterexample_GA_ext
import Theorems.hex_8d.hex_19.Thm_GlobalTheory_AutFunCounterexample_gram_pull
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_1f.hex_b3.Thm_GlobalTheory_AutFunCounterexample_split_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
namespace GlobalTheory.AutFunCounterexample
theorem _root_.solution (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V) (hι : HSpace.IsIsomEmb B A ι)
    {g₁ g₂ : GA D A} {g' : GA D B} (h₁ : EmbRel A B ι g₁ g') (h₂ : EmbRel A B ι g₂ g') : g₁ = g₂ := by
  set P := frameMat A B ι with hP
  set T := cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * A.gram with hT
  have hG : T * P = B.gram := gram_pull A B ι hι
  have hu : IsUnit B.gram.det := (gram_det_ne B).isUnit
  set N : Matrix (Fin A.rank) (Fin A.rank) D.host.E := 1 - P * (B.gram⁻¹ * T) with hN
  have hTN : T * N = 0 := by
    rw [hN, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have key : ∀ g : GA D A, EmbRel A B ι g g' → (matHom A g).1 * N.map (incA D) = N.map (incA D) := by
    intro g hg
    ext i j
    have := hg.2 (fun k => N k j) (by funext k; exact congr_fun (congr_fun hTN k) j)
    exact congr_fun this i
  apply GA_ext
  exact split_gen (incA D) P (B.gram⁻¹ * T) _ _ ((key g₁ h₁).trans (key g₂ h₂).symm) (h₁.1.trans h₂.1.symm)
end GlobalTheory.AutFunCounterexample
