-- Prove2me | solution 1 for RamanujanPetersson.ThetaCube.cube_theta_degree_relations
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:31:05.402686+00:00
-- url     : https://prove2.me/submissions/df795634-161f-4e90-95bd-b7d0b7cabb76

import Mathlib
import Definitions.hex_0a.hex_46.Def_RPLib_F2_064
set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
open RamanujanPetersson
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare RamanujanPetersson.ThetaCube
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

theorem solution
    {K : Type u} [Field K] [DecidableEq (RatFunc K)]
    {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
    (hg : 0 < genusFK K F) :
    ∃ (P0 : Place K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F), pt (Jac K F) x0 ∉ W P0 ∧
      ∀ (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g) (π : Jac K F ⟶ Jac K F) [IsMonHom π],
        ((∃ x : (Jac K F).left, (g : ℕ∞) ≤ Order.height x) → formTh K F g hdim (fun _ => cD P0 x0 π 1) ≠ 0) ∧
        (∀ G : ℤ[X], formTh K F g hdim (fun _ => cD P0 x0 π G) =
          (IsogDegA.degree (IsogDegB.polyEnd π G).left : ℤ) * formTh K F g hdim (fun _ => cD P0 x0 π 1)) ∧
        (∀ a b : ℤ[X], ∃ e : AlgebraicCycle (Jac K F).left ℤ, ∀ n : ℤ,
          cD P0 x0 π (n * a + b) - (n ^ 2 • cD P0 x0 π a + n • e + cD P0 x0 π b) ∈
            DegPoly.numKer (formTh K F g hdim)) ∧
        cD P0 x0 π 0 ∈ DegPoly.numKer (formTh K F g hdim) := by
  exact degPoly_D hg
