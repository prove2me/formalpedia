-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.real_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:00.003366+00:00
-- url     : https://prove2.me/submissions/e129cc2f-6594-4e4d-9e46-19f62cc0fe83

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_f9.hex_99.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_real_maj
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem _root_.solution {T : Type} [Fintype T] (a b c : ℕ) (ι : Fin c → Fin b) (f : SchwartzMap (T → Fin a → Fin b → ℂ) ℂ) :
    ∃ F : SchwartzMap (T → Fin a → Fin c → ℂ) ℂ, (∀ u, 0 ≤ (F u).re ∧ (F u).im = 0) ∧
      ∀ v, ‖f v‖ ≤ (F fun τ i j => v τ i (ι j)).re := by
  refine real_maj (T → Fin a → Fin c → ℂ) (T → Fin a → Fin b → ℂ) (fun v τ i j => v τ i (ι j)) (fun v => ‖f v‖) fun N => ?_
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun v => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl f v
  rw [norm_iteratedFDeriv_zero] at h
  refine le_trans ?_ h
  have hP : ‖(fun τ i j => v τ i (ι j) : T → Fin a → Fin c → ℂ)‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun τ =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
          (norm_le_pi_norm (v τ i) (ι j)).trans ((norm_le_pi_norm (v τ) i).trans (norm_le_pi_norm v τ))
  gcongr
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
