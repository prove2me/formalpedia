-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SubFrob.isLatOf_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:57:00.908216+00:00
-- url     : https://prove2.me/submissions/a4c2ec54-68ff-4364-b02a-07593b8ba18a

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_b2.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulPStatement
import Definitions.hex_f0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspaceStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
theorem _root_.solution (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V] (i : C.I)
    {m r : ℕ} (L : AddSubgroup V) (W : Submodule K V) (b : Module.Basis (Fin (m + r)) K V)
    (c : Module.Basis (Fin m) K W) (h : ∀ j, b (Fin.castAdd _ j) = c j) (hL : IsLatOf C i b L) :
    IsLatOf C i c (L.comap W.subtype.toAddMonoidHom) := by
  intro x
  have hx : (x : V) = ∑ k, (Fin.addCases (motive := fun _ => K) (fun j => c.repr x j) (fun _ => 0) k) • b k := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_smul, Finset.sum_const_zero, add_zero, h]
    have := congrArg W.subtype (c.sum_repr x)
    rw [map_sum] at this
    exact this.symm
  have hr : ∀ k, b.repr (x : V) k =
      Fin.addCases (motive := fun _ => K) (fun j => c.repr x j) (fun _ => 0) k := by
    intro k
    conv_lhs => rw [hx, b.repr_sum_self]
  rw [AddSubgroup.mem_comap]
  change (x : V) ∈ L ↔ _
  rw [hL]
  constructor
  · intro H q
    have := H (Fin.castAdd _ q)
    rwa [hr, Fin.addCases_left] at this
  · intro H q
    rw [hr]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) q
    · rw [Fin.addCases_left]; exact H j
    · rw [Fin.addCases_right]; simp
end GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
