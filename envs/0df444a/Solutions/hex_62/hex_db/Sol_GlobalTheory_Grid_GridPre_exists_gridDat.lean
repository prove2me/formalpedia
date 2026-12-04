-- Prove2me | solution 1 for GlobalTheory.Grid.GridPre.exists_gridDat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:07.608139+00:00
-- url     : https://prove2.me/submissions/f26a54a9-d142-4815-94d2-c5fab6ea45db

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Theorems.hex_23.hex_ea.Thm_GlobalTheory_Grid_GridPre_meas_zero
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
open GlobalTheory.SignedHC
variable {D : D7}
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.Grid
namespace GridPre
theorem _root_.solution {R : RealDat D A Ks} (G : GridPre R) (hG : G.Is) (h : G.HasLifts) :
    ∃ G' : GridDat R, G'.toGridPre = G ∧ G'.Is := by
  have ex : ∀ {α : Type} [Zero α] {p : Prop} {q : α → Prop}, (p → ∃ a, q a) → ∃ a, p → q a := fun {α} _ {p} {q} H => by
    by_cases hp : p
    · exact (H hp).imp fun _ ha _ => ha
    · exact ⟨0, fun h => absurd h hp⟩
  choose x0 hx0 using fun i f => ex fun c : i < D.R.m ∧ IsFinVec R.ψ R.θ true (G.V (i + 1) 0) (G.V i 0) f =>
    h.X A.μ0 i 0 c.1 (Nat.zero_le _) f c.2
  choose x1 hx1 using fun t i j f =>
    ex fun c : i < D.R.m ∧ j + 1 ≤ D.R.m ∧ IsFinVec R.ψ R.θ true (G.V (i + 1) (j + 1)) (G.V i (j + 1)) f =>
      h.X t i (j + 1) c.1 c.2.1 f c.2.2
  choose th hth using fun t i j f =>
    ex fun c : i ≤ D.R.m ∧ j < D.R.m ∧ IsFinVec R.ψ R.θ false (G.V i j) (G.V i (j + 1)) f => h.th t i j c.1 c.2.1 f c.2.2
  choose cl hcl using fun t j f =>
    ex fun c : j < D.R.m ∧ IsFinVec R.ψ R.θ false (G.Xp j) (G.Xp (j + 1)) f => h.col t j c.1 f c.2
  choose dn hdn using fun i f => ex fun c : i < D.R.m ∧ IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f => h.dn i c.1 f c.2
  choose up hup using fun i f => ex fun c : i < D.R.m ∧ IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f => h.up i c.1 f c.2
  refine ⟨⟨G, x0, x1, th, cl, dn, up⟩, rfl, hG, fun t i j a b f c => ?_, fun t i j a b f c => hth t i j f ⟨a, b, c⟩,
    fun t j a f c => hcl t j f ⟨a, c⟩, fun i a f c => hdn i f ⟨a, c⟩, fun i a f c => hup i f ⟨a, c⟩⟩
  cases j with
  | zero =>
    have := hx0 i f ⟨a, c⟩
    rw [G.meas_zero] at this
    show (G.X i 0).IsLift R.ψ R.θ true (G.meas t i 0) f (x0 i f)
    rwa [G.meas_zero]
  | succ j => exact hx1 t i j f ⟨a, b, c⟩
end GridPre
end GlobalTheory.Grid
