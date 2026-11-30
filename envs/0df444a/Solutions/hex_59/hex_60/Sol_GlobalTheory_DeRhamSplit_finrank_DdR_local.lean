-- Prove2me | solution 1 for GlobalTheory.DeRhamSplit.finrank_DdR_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:57.115097+00:00
-- url     : https://prove2.me/submissions/22a6e5f3-c77a-4ce3-80bf-13ab2e9d149d

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Theorems.hex_09.hex_9a.Thm_GlobalTheory_DeRhamSplit_finrank_DdR_finsum
import Theorems.hex_b6.hex_24.Thm_GlobalTheory_DeRhamSplit_card_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSplit
open Module TensorProduct
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations
namespace GlobalTheory.DeRhamSplit
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : Loc.FinExt l)
    (h : ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] Loc.Om l) (x : ↥K.1), τ x ∈ LL.1) {m : ℕ} (hm : 0 < m)
    (ρ : Representation ↥LL.1 ↥(Loc.GK K) (Fin m → ↥LL.1))
    (hρ : finrank ↥LL.1 ↥(DdR (P.PD K) ρ) = finrank ℚ_[l] ↥K.1 * m) (a : ℤ) :
    finrank ↥LL.1 ↥(DdR (P.PD K) ρ) =
      ∑ᶠ τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, finrank ↥LL.1 ↥(DdRE (P.PD K) ρ τ) ∧
    finrank ↥LL.1 ↥(DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := Fin m → ↥LL.1) a) =
      ∑ᶠ τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, finrank ↥LL.1 ↥(FildR (P.PD K) ρ τ a) := by
  have hK : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hpos : 0 < finrank ↥LL.1 ↥(DdR (P.PD K) ρ) := by
    rw [hρ]
    exact Nat.mul_pos Module.finrank_pos hm
  have hD : FiniteDimensional ↥LL.1 ↥(DdR (P.PD K) ρ) := FiniteDimensional.of_finrank_pos hpos
  have hc := card_emb _ _ h
  exact finrank_DdR_finsum (P.PD K) ρ hc a
end GlobalTheory.DeRhamSplit
