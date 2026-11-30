-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.sat_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:37:40.367124+00:00
-- url     : https://prove2.me/submissions/edb6388d-f724-4188-be85-d36fc7ed0787

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_79.hex_1e.Thm_Formalism_HN_shiftInv_isSat_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (A : Submodule (𝓞 K) V) (hA : A.FG) (W : Submodule K V) :
    IsSat (Formalism.HermitianLatticesTheory.realize b X) A (A ⊓ W.restrictScalars (𝓞 K)) := by
  have hfd : FiniteDimensional K V := Module.Finite.of_basis b
  obtain ⟨hlat, -, -⟩ := plLat K V ι b X hX A hA
  rw [shiftInv_isSat_iff (Formalism.HermitianLatticesTheory.realize b X) hlat]
  refine ⟨inf_le_left, fun N h1 h2 h3 => ?_⟩
  obtain ⟨-, hr1, -⟩ := plLat K V ι b X hX N (Submodule.FG.of_le hA h2)
  obtain ⟨-, hr2, -⟩ := plLat K V ι b X hX (A ⊓ W.restrictScalars (𝓞 K))
    (Submodule.FG.of_le hA inf_le_left)
  rw [hr1, hr2] at h3
  have h4 := Nat.eq_of_mul_eq_mul_left Module.finrank_pos h3
  have hsp : Submodule.span K ((A ⊓ W.restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V) =
      Submodule.span K (N : Set V) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono h1) h4.symm
  refine le_antisymm (fun x hx => ⟨h2 hx, ?_⟩) h1
  have h5 : Submodule.span K (N : Set V) ≤ W := by
    rw [← hsp, Submodule.span_le]
    exact fun z hz => hz.2
  exact h5 (Submodule.subset_span hx)
end GlobalTheory.Count.PerpStep
