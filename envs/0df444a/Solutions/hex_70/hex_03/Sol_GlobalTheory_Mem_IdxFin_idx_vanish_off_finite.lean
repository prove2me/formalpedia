-- Prove2me | solution 1 for GlobalTheory.Mem.IdxFin.idx_vanish_off_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:13:24.119451+00:00
-- url     : https://prove2.me/submissions/675dfb7e-417d-4925-a30c-2d2b116995fe

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
import Theorems.hex_d3.hex_d9.Thm_GlobalTheory_Mem_IdxFin_lidx_finite
import Theorems.hex_ff.hex_e0.Thm_GlobalTheory_Mem_IdxFin_TjL_fg
import Theorems.hex_b7.hex_ff.Thm_GlobalTheory_Mem_IdxFin_thImg_fg
import Theorems.hex_fc.hex_3e.Thm_GlobalTheory_Mem_IdxFin_jw_finite
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IdxFin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
namespace GlobalTheory.Mem.IdxFin
theorem _root_.solution : ∀ (D : D7) (X : DivX D), IdxDefs D X → Idx.HermRat D → Idx.PrRat D → ∃ P : Finset ℕ, ∀ w, D.what₂.places.resChar w ∉ P → ∀ j, 1 ≤ j → j ≤ D.R.m → D.what₂.Ij D.what₂.mu0 j w = 0 ∧ D.what₂.jw D.what₂.mu0 j w = 0 := by
  intro D X hI _ hP
  classical
  have hN : ∀ j ∈ Set.Icc 1 D.R.m,
      ({w | Idx.IjIdx X D.what₂.mu0 j w ≠ 0} ∪ {w | Idx.jwIdx D D.what₂.mu0 j w ≠ 0}).Finite := by
    intro j hj
    have hfg := TjL_fg D D.what₂.mu0 j (hP _ j hj.1 hj.2)
    refine Set.Finite.union ?_ (jw_finite j hfg)
    exact (lidx_finite (X.MjH j).L (Idx.thTj X D.what₂.mu0 j) (X.MjH_good j).2.1
      (thImg_fg X _ j _ hfg)).preimage D.plEq.injective.injOn
  have hf := ((Set.finite_Icc 1 D.R.m).biUnion hN).image D.what₂.places.resChar
  refine ⟨hf.toFinset, fun w hw j h1 h2 => ?_⟩
  rw [hI.Ij_def _ j w h1 h2, hI.jw_def _ j w h1 h2]
  by_contra hn
  rw [not_and_or] at hn
  exact hw (hf.mem_toFinset.2 ⟨w, Set.mem_biUnion (x := j) ⟨h1, h2⟩ hn, rfl⟩)
end GlobalTheory.Mem.IdxFin
