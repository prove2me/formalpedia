-- Prove2me | solution 1 for GlobalTheory.K4.wkTop_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:58:35.133833+00:00
-- url     : https://prove2.me/submissions/1e9a515b-2bd6-4bfb-8185-b11cc8a3a7ae

import Mathlib
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheoremStatement
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
import Theorems.hex_6f.hex_57.Thm_GlobalTheory_K4_TopEta_spec_of_units
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_4e.hex_79.Thm_GlobalTheory_K4_TopUnits_isTopUnit_topU_topV
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_K4_pow_dvd_topLevel
import Theorems.hex_8a.hex_ec.Thm_GlobalTheory_K4_wkTop_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
attribute [local instance] algMdl
namespace GlobalTheory.K4
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε)
    (l n r N : ℕ) (x : ZMod N) (c d : ℕ), l.Prime → 0 < N → 1 ≤ r + n → Nat.Coprime l N → 1 < c → 1 < d →
    Nat.Coprime c (6 * l * N) → Nat.Coprime d (6 * l * N) →
    (∃ η, IsTopEta X (l ^ (r + n) * N) (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
      (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d)) η) ∧
    ∀ σ ∈ fixMu Ω (l ^ (r + n) * N),
      IsTopW (K := topL X (l ^ (r + n) * N)) (topZeta X (l ^ (r + n) * N) l n)
        (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
        (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d))
        (topEta X (l ^ (r + n) * N) (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
          (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d)))
        (topLift X (l ^ (r + n) * N) σ)⁻¹ ⟨wkTop X l n r N x c d σ, wkTop_mem X l n r N x c d σ⟩ := by
  intro Ω _ _ _ ε X l n r N x c d hl hN hs hlN hc1 hd1 hc hd
  obtain ⟨hu, hv⟩ := TopUnits.isTopUnit_topU_topV X x hl hN hs hlN hc1 hd1 hc hd
  obtain ⟨h1, h2⟩ := TopEta.spec_of_units X (mul_ne_zero (pow_ne_zero _ hl.ne_zero) hN.ne') hl.ne_zero
    (pow_dvd_topLevel l n r N) hu hv
  exact ⟨h1, fun σ _ => h2 _⟩
end GlobalTheory.K4
