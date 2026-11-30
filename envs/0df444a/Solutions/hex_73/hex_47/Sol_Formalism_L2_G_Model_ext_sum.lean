-- Prove2me | solution 1 for Formalism.L2.G.Model.ext_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:54:46.686962+00:00
-- url     : https://prove2.me/submissions/32544f3a-be73-4497-8199-720a034e1797

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem aux_ext_sum {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) (g : Formalism.L2.G.Model.UU k μ) (t : Fin (k + 1)) :
    ((∑ a, Formalism.L2.G.Model.ext μ g.1 a t : ℕ) : ℤ) = μ t := by
  rw [Fin.sum_univ_castSucc]
  induction t using Fin.lastCases with
  | last =>
    simp [Formalism.L2.G.Model.ext, hμ]
  | cast t' =>
    have hb := ((Formalism.L2.G.Model.mem_gtBox' μ _).mp g.2.2 t').2
    simp only [Formalism.L2.G.Model.ext, Fin.lastCases_castSucc, Fin.lastCases_last]
    have h0 : 0 ≤ μ t'.castSucc - ((∑ b, g.1 b t' : ℕ) : ℤ) := by
      have : ((∑ b, g.1 b t' : ℕ) : ℤ) ≤ μ t'.castSucc := hb
      omega
    rw [Nat.cast_add, Int.toNat_of_nonneg h0]
    ring
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
theorem _root_.solution {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) (g : UU k μ) (t : Fin (k + 1)) :
    ((∑ a, ext μ g.1 a t : ℕ) : ℤ) = μ t  := by
  exact aux_ext_sum μ hμ g t

