-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.kill_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:19:18.517745+00:00
-- url     : https://prove2.me/submissions/542892f8-01f7-45db-bba9-d1780f49c994

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {T : ℕ} (hT : T.Prime) (hM : Nat.card M = T)
    (p q : A) (hpq : p * q = (T : A)) : (∀ m : M, p • m = 0) ∨ ∀ m : M, q • m = 0 := by
  haveI : Fact (Nat.card M).Prime := ⟨hM ▸ hT⟩
  haveI : Finite M := Nat.finite_of_card_ne_zero (hM ▸ hT.ne_zero)
  let φ : M →+ M := DistribMulAction.toAddMonoidHom M p
  rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card φ.range with h | h
  · left
    intro m
    have h1 : φ m ∈ φ.range := ⟨m, rfl⟩
    rw [h] at h1
    exact h1
  · right
    intro m
    have h1 : m ∈ φ.range := by rw [h]; trivial
    obtain ⟨m', rfl⟩ := h1
    show q • p • m' = 0
    rw [smul_smul, mul_comm, hpq, Nat.cast_smul_eq_nsmul, ← hM]
    exact card_nsmul_eq_zero'
end GlobalTheory.Mem.Col2.Reside
