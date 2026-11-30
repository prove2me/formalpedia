-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.pairJ_congrGV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:48:07.775266+00:00
-- url     : https://prove2.me/submissions/fc7783fd-d0f9-42c4-b2b3-05a30e4f3ed1

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {ρ : ℕ} {X : Type} {w : List C.Letter}
    (Ξ : (Wd.Ix (Fin w.length) → B.Mat k ρ → X) → (Wd.Ix (Fin w.length) → B.Mat k ρ → X) → ℂ)
    (hΞ : ∀ x x' y y', (∀ a, ∀ g ∈ B.GV k ρ, x a g = y a g) → (∀ a, ∀ g ∈ B.GV k ρ, x' a g = y' a g) →
      Ξ x x' = Ξ y y') :
    ∀ (ys : List ℝ) (x y : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat k ρ → X)
      (x' y' : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat k ρ → X),
      (∀ a, ∀ g ∈ B.GV k ρ, x a g = y a g) → (∀ a, ∀ g ∈ B.GV k ρ, x' a g = y' a g) →
      KB.pairJ Ξ ys x x' = KB.pairJ Ξ ys y y'
  | [], x, y, x', y', hx, hx' => hΞ x x' y y' hx hx'
  | _ :: ys, x, y, x', y', hx, hx' => by
      unfold KB.pairJ
      rw [solution Ξ hΞ ys _ (fun e => y (Fin.cons (1 : Fin 2) e)) _ (fun e => y' (Fin.cons (0 : Fin 2) e))
          (fun e => hx _) (fun e => hx' _),
        solution Ξ hΞ ys _ (fun e => y (Fin.cons (0 : Fin 2) e)) _ (fun e => y' (Fin.cons (1 : Fin 2) e))
          (fun e => hx _) (fun e => hx' _)]
end Formalism.FourierDecayAlt.P.PBG
