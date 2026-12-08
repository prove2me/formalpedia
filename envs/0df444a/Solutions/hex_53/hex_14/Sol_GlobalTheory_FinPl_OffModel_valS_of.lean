-- Prove2me | solution 1 for GlobalTheory.FinPl.OffModel.valS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:53:00.065145+00:00
-- url     : https://prove2.me/submissions/05be2dc7-8c43-4cec-9bdf-fcf106f3cba6

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OffModel
variable {D : D7} {u : D.what₂.Word} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
variable {d : Dat D u} {o : OffDat d k ι}
namespace GlobalTheory.FinPl.OffModel
theorem _root_.solution (R : RdT o) (S : ∀ j, Col D u j →ₗ[ℂ] Col D u j) (ε : ℕ → ι → 𝓀[k]ˣ)
    (hS : ∀ j, j ≤ D.R.m → ∀ ψ ∈ d.Ram j, ∀ y, d.rd j (S j ψ) y =
      o.I.foldr (fun i φ => sOp (o.β j i) (o.Q j i) o.q (resChar (o.χ i) (o.hχ i) o.q) (ε j i) φ) (d.rd j ψ y))
    (hV : ∀ j σ h, ValAd o j σ h (ε j)) : (withS d S).ValS := by
  intro j σ h P₁ P₂ a ha a' ha'
  obtain ⟨C, hC, H⟩ := hV j σ h P₁ P₂ a ha a' ha'
  refine ⟨C, hC, fun ψ hψ y => ?_⟩
  have hj : j ≤ D.R.m := by omega
  have := H _ (R.ram j hj ψ hψ y)
  rw [← hS j hj ψ hψ y] at this
  exact this
end GlobalTheory.FinPl.OffModel
