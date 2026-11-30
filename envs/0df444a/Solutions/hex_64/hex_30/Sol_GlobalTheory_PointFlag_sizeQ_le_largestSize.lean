-- Prove2me | solution 1 for GlobalTheory.PointFlag.sizeQ_le_largestSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:20.379141+00:00
-- url     : https://prove2.me/submissions/03120b18-46f5-4446-8d14-26076b1b6311

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_dd.hex_06.Thm_GlobalTheory_PointFlag_rk_lt
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu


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
open GlobalTheory GlobalTheory.PointFlag
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
  (X : InfinitePlace K → Matrix ι ι ℂ)
namespace GlobalTheory.PointFlag
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A S : Submodule (𝓞 K) V} (hA : A.FG)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize b X) A S) (hne : S ≠ A) : sizeQ b X A S ≤ largestSize b X A := by
  have h0 : A ≠ ⊥ := by
    rintro rfl
    exact hne (le_bot_iff.1 hS.1)
  have hlat := (plLat K V ι b X hX A hA).1
  obtain ⟨-, -, hsQ, -, hlarge, -⟩ := sizeMu K V ι b X hX A hA h0
  set ρ := Formalism.HermitianLatticesTheory.realize b X
  have hq := (satBasic (𝓞 K) V _ ρ A hlat).2.2.2.2.2.2.2 S hS
  have hlt : rk ρ S < rk ρ A := rk_lt b X hX hA hS hne
  have hmin := ((muChar (𝓞 K) V _ ρ A hlat h0).2.1 (muMin ρ A)).1 le_rfl S hS.1
  have hslQ : muMin ρ A ≤ Formalism.F.slope (Formalism.F.quot (zl ρ A) (zl ρ S)) := by
    have hr : (Formalism.F.rk (Formalism.F.quot (zl ρ A) (zl ρ S)) : ℝ) = (rk ρ A : ℝ) - rk ρ S := by
      rw [hq.1, Nat.cast_sub hq.2.1]
    have hrpos : (0 : ℝ) < (rk ρ A : ℝ) - rk ρ S := by
      have : (rk ρ S : ℝ) < rk ρ A := by exact_mod_cast hlt
      linarith
    unfold Formalism.F.slope
    rw [hr, le_div_iff₀ hrpos, hq.2.2]
    exact hmin
  rw [hlarge, hsQ S hS hne]
  exact Real.exp_le_exp.2 (by linarith)
end GlobalTheory.PointFlag
