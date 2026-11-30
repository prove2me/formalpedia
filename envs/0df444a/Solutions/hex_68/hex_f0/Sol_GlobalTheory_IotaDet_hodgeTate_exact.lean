-- Prove2me | solution 1 for GlobalTheory.IotaDet.hodgeTate_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:51.330825+00:00
-- url     : https://prove2.me/submissions/24e2adb1-0b8b-42cd-b90b-1819c6938753

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_33.hex_c2.Thm_GlobalTheory_IotaDet_ker_eq_range_of
import Theorems.hex_10.hex_04.Thm_GlobalTheory_Sandwich_HodgeTateBound_mul_swap
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_fontaineAinf_localDomain_xiAdic_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (h : ℕ) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (D : GlobalTheory.Sandwich.Datum ε h Λ),
      LinearMap.ker (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) = LinearMap.range (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D) ∧
      LinearMap.ker (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D) = LinearMap.range (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε h Λ _ _ D
  obtain ⟨hdom, -, hker, hs, hν, hξ, -⟩ := GlobalTheory.T.fontaineAinf_localDomain_xiAdic_order p C v O hv ε hε
  have hμ : mu ε ≠ 0 := by
    rw [← xi_mul_nu]
    refine mul_ne_zero hξ ?_
    intro h0; apply hν; rw [h0, map_zero]
  haveI : IsFractionRing O C := hv.isFractionRing
  have hFG := HodgeTateBound.mul_swap hμ D.G_mul_F
  exact ⟨ker_eq_range_of _ hs hker hξ hν (xi_mul_nu ε) hFG D.G_mul_F,
    ker_eq_range_of _ hs hker hξ hν (xi_mul_nu ε) D.G_mul_F hFG⟩
end GlobalTheory.IotaDet
