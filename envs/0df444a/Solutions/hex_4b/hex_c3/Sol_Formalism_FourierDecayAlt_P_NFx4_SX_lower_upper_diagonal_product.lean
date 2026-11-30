-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.lower_upper_diagonal_product
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:56:32.885004+00:00
-- url     : https://prove2.me/submissions/34b7aff5-d826-4a26-ab29-03041f06fc67

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
theorem _root_.solution (u v : ℂ) : d.L.GG * d.x v * d.L.l0 v * (d.L.GG * d.x u * d.L.m0 u) =
    d.x v * d.x u * (d.L.GG * d.L.l0 v * d.L.GG * d.L.m0 u)  := by
  have cg : ∀ f, Commute (d.κ f) d.L.GG := fun f => (hd.kc f).2.2.2.2.1
  have cm : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.m0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.m0
    exact (hd.kc f).2.1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  have cl : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.l0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.l0
    exact (hd.kc f).1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  unfold Formalism.FourierDecayAlt.Q.NFData.x
  have c1 : Commute (d.κ fun ρ => M.xC P ρ u) (d.L.GG * d.L.l0 v * d.L.GG) := ((cg _).mul_right (cl _ v)).mul_right (cg _)
  have e1 : d.L.GG * (d.κ fun ρ => M.xC P ρ v) = (d.κ fun ρ => M.xC P ρ v) * d.L.GG := (cg _).eq.symm
  calc d.L.GG * (d.κ fun ρ => M.xC P ρ v) * d.L.l0 v * (d.L.GG * (d.κ fun ρ => M.xC P ρ u) * d.L.m0 u)
      = (d.κ fun ρ => M.xC P ρ v) * ((d.L.GG * d.L.l0 v * d.L.GG) * (d.κ fun ρ => M.xC P ρ u)) * d.L.m0 u := by
        rw [e1]; simp only [mul_assoc]
    _ = _ := by rw [← c1.eq]; simp only [mul_assoc]

