-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.splitComponent_wittZero_besselYZeroPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:58:33.183112+00:00
-- url     : https://prove2.me/submissions/2b22011f-9d43-4f8d-90d5-c6287e3d0cb5

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : Place D k) {ρ : ℕ} {s : k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
  {B : BesLev D ρ} {FA : Frame k B.A.rank n'} {F₀ : Frame k B.V₀.rank (n' ⊕ Unit)}
  {FV : Frame k B.V.rank (n' ⊕ Fin (c + 1))}
  {J : JacLev D ρ} {G₀ : Frame k J.W₀.rank n} {FW : Frame k J.W.rank (n ⊕ Fin c)}
namespace GlobalTheory.FlatTransLaw
theorem _root_.solution (t : Fin B.V.rank) (i : Fin ρ) : p.π ((B.d.j0 ⬝ yZero B.V₀ ρ (vecB B.o B.ζ)) t i) =
    -(p.pr ((B.d.i₀ *ᵥ vecB B.o B.ζ) t) * if i.val + 1 = ρ then 1 else 0) := by
  have h0 : ∀ u, p.π (yZero B.V₀ ρ (vecB B.o B.ζ) u i) =
      -(p.pr (vecB B.o B.ζ u) * if i.val + 1 = ρ then 1 else 0) := by
    intro u
    rw [yZero, Matrix.neg_apply, zEll, Matrix.vecMulVec_apply, map_neg, map_mul, ell, apply_ite p.π, map_one, map_zero]
    rfl
  rw [Matrix.mul_apply, map_sum, Place.pr, Matrix.mulVec, dotProduct, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, h0, map_mul, map_mul, mul_assoc, mul_neg]
  rfl
end GlobalTheory.FlatTransLaw
