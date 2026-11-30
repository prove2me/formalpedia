-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.matrix_good_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:59:14.042974+00:00
-- url     : https://prove2.me/submissions/d953a624-98bd-4567-9a1d-75a675d2959d

import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution {M N : Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V))} (hM : SlopeTestChoicesGrowth M) (hN : SlopeTestChoicesGrowth N) : SlopeTestChoicesGrowth (M * N)  := by
  have sm : ∀ {ι : Type _} (s : Finset ι) (T : ι → D.Op (B.Mat k ρ → V)), (∀ i ∈ s, OpG (T i)) → OpG (∑ i ∈ s, T i) := by
    intro ι s T h
    classical
    induction s using Finset.induction_on with
    | empty => intro f f2 _ g _; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro f f2 hf g hg
      have h1 := h a (Finset.mem_insert_self _ _) f f2 hf g hg
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) f f2 hf g hg
      exact congrArg₂ (· + ·) h1 h2
  intro a b
  rw [Matrix.mul_apply]
  refine sm _ _ (fun c _ => ?_)
  intro f f2 hf g hg
  exact hM a c _ _ (fun x hx => hN c b f f2 hf x hx) g hg

