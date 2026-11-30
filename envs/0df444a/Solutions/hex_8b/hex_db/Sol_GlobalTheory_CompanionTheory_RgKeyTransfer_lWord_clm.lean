-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:42.269153+00:00
-- url     : https://prove2.me/submissions/6f3c6de9-0773-455b-a6ef-9ce911db5395

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (ℓ : E →L[ℂ] E') {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    {P : Matrix (Fin n) (Fin n) ℂ → E} (hP : ∀ D, DifferentiableOn ℂ (lWord D P) U)
    (D : List (Matrix (Fin n) (Fin n) ℂ)) :
    Set.EqOn (lWord D fun y => ℓ (P y)) (fun y => ℓ (lWord D P y)) U := by
  induction D with
  | nil => exact fun _ _ => rfl
  | cons Z D ih =>
    intro z hz
    have hev : lWord D (fun y => ℓ (P y)) =ᶠ[𝓝 z] fun y => ℓ (lWord D P y) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => ih hy
    have hd := ((hP D).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have h := (ℓ.hasFDerivAt.comp z hd).fderiv
    show fderiv ℂ (lWord D fun y => ℓ (P y)) z (Z * z) = ℓ (fderiv ℂ (lWord D P) z (Z * z))
    rw [hev.fderiv_eq]
    exact DFunLike.congr_fun h _
end GlobalTheory.CompanionTheory.RgKeyTransfer
