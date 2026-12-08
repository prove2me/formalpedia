-- Prove2me | solution 1 for GlobalTheory.LocSympl.halves_at_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:22:28.647903+00:00
-- url     : https://prove2.me/submissions/a0f289e0-7998-4d00-943f-260885e942e4

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
import Theorems.hex_b2.hex_a1.Thm_GlobalTheory_LocSympl_up_half
import Theorems.hex_b0.hex_72.Thm_GlobalTheory_LocSympl_down_up
import Theorems.hex_8a.hex_14.Thm_GlobalTheory_LocSympl_up_down
import Theorems.hex_5b.hex_c2.Thm_GlobalTheory_LocSympl_hO_up_up
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_LocSympl_psi_sympl_up
import Theorems.hex_34.hex_52.Thm_GlobalTheory_LocSympl_exists_pairing
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_5f.hex_5d.Thm_GlobalTheory_LocMod_Witness_down_up
import Theorems.hex_a1.hex_93.Thm_GlobalTheory_LocMod_Witness_up_down
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_LocMod_Witness_up_half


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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSympl
namespace GlobalTheory.LocSympl
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (S T : HSp D) (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle), p.IsChar ψ ψk → (∀ x, IsHalf p.e (p.up FS FT x) ∧ p.down FS FT (p.up FS FT x) = x) ∧ (∀ z : WO S T, IsHalf p.e z → p.up FS FT (p.down FS FT z) = z) ∧ (∀ x y, symplO S T (p.up FS FT x) (p.up FS FT y) = 0) ∧ (∀ t (y : WO S T), IsHalf (cA D p.e) y → ψ (symplO S T (p.up FS FT t) y) = ψk (p.π (hO S T (p.up FS FT t) y))) ∧ ∀ b : Matrix Y Y' k, ∃ y : WO S T, IsHalf (cA D p.e) y ∧ ∀ t, p.π (hO S T (p.up FS FT t) y) = ∑ r, ∑ q, b r q * t r q := by
  intro D k _ _ _ _ p Y Y' _ _ _ _ S T FS FT ψ ψk hχ
  exact ⟨fun x => ⟨up_half p FS FT x, down_up p FS FT x⟩, fun z hz => up_down p FS FT z hz,
    fun x y => by unfold symplO; rw [hO_up_up, mul_zero, map_zero],
    fun t y _ => psi_sympl_up p FS FT ψ ψk hχ t y, fun b => exists_pairing p FS FT b⟩
end GlobalTheory.LocSympl
