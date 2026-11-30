-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.tiedRel_invClosed
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:59:11.998645+00:00
-- url     : https://prove2.me/submissions/c1000bd8-b2f6-4aee-a1a0-dffd6a67f2e8

import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))
theorem _root_.solution : (intertwiningRelation τ).InvClosed  := by
  have act_mul : ∀ (a b : MA.A P (MA.DQ P)) (f : M.Ty P → MA.SmQ P.r P.TT),
      MA.actA P (a * b) f = MA.actA P a (MA.actA P b f) := by
    intro a b f
    funext π
    have key : ∀ (s : Finset (M.Ty P)) (g : M.Ty P → (MA.DQ P).Pr) (v : MA.SmQ P.r P.TT),
        (∑ j ∈ s, g j).1 v = ∑ j ∈ s, (g j).1 v := by
      intro s g v
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
    have h1 : ∀ x, ((a * b) π x).1 (f x) = ∑ j, (a π j).1 ((b j x).1 (f x)) :=
      fun x => key Finset.univ (fun j => a π j * b j x) (f x)
    have h2 : ∀ j, (a π j).1 (∑ x, (b j x).1 (f x)) = ∑ x, (a π j).1 ((b j x).1 (f x)) := fun j => map_sum _ _ _
    refine Eq.trans (show MA.actA P (a * b) f π = ∑ x, ∑ j, (a π j).1 ((b j x).1 (f x)) from
      Finset.sum_congr rfl (fun x _ => h1 x)) ?_
    refine Eq.trans Finset.sum_comm ?_
    exact Finset.sum_congr rfl (fun j _ => (h2 j).symm)
  have act_one : ∀ f : M.Ty P → MA.SmQ P.r P.TT, MA.actA P (1 : MA.A P (MA.DQ P)) f = f := by
    intro f
    funext π
    have hd : (1 : MA.A P (MA.DQ P)) π π = 1 := Matrix.one_apply_eq π
    have ho : ∀ x, x ≠ π → (1 : MA.A P (MA.DQ P)) π x = 0 := fun x hx => Matrix.one_apply_ne (Ne.symm hx)
    unfold MA.actA
    refine (Finset.sum_eq_single π (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact (congrArg (fun z => z.1 (f x)) (ho x hx)).trans rfl
    · exact (congrArg (fun z => z.1 (f π)) hd).trans rfl
  have inv : ∀ (a b : Q.Pr V) (a' b' : MA.A P (MA.DQ P)),
      (∀ Φ, τ (a.1 Φ) = MA.actA P a' (τ Φ)) → a * b = 1 → b' * a' = 1 → ∀ Φ, τ (b.1 Φ) = MA.actA P b' (τ Φ) := by
    intro a b a' b' h h1 h2 Φ
    have e : a.1 (b.1 Φ) = Φ := by
      have := congrArg (fun x : Q.Pr V => x.1 Φ) h1
      exact this
    have k := h (b.1 Φ)
    rw [e] at k
    rw [k, ← act_mul, h2, act_one]
  intro a a' b b' hr h1 h2 h3 h4
  refine ⟨inv a b a' b' hr.1 h1 h4, inv (star a) (star b) (star a') (star b') hr.2 ?_ ?_⟩
  · rw [← star_mul, h2, star_one]
  · rw [← star_mul, h3, star_one]

