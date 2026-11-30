-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.exists_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:30.900122+00:00
-- url     : https://prove2.me/submissions/044030f7-6b2f-40e3-8e38-fab44727e0fe

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_c3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtendsStatement
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPermNormalizedMinorsStatement
import Definitions.hex_dd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuDecompositionOfMinorsStatement
import Definitions.hex_cc.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicIndependentOfAdjoinStatement
import Definitions.hex_81.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmoothStatement
import Definitions.hex_d6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureEqualStatement
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGeneric
import Theorems.hex_e9.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_exists_normAt
import Theorems.hex_1a.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_normAt_zero
import Theorems.hex_05.hex_91.Thm_GlobalTheory_T_exists_perm_normalized_minors
import Theorems.hex_cf.hex_03.Thm_GlobalTheory_T_normalized_minor_extends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [Field F] (O : Subring F) [IsLocalRing O] {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) F) (N : Matrix (Fin r) (Fin n) F) (hA : ∀ a b, A a b ∈ O)
    (hN : ∀ a b, N a b ∈ O) (hNA : N * A = 1) (Y : Matrix (Fin r) (Fin r) F)
    (hs : ∀ i : Fin r, ∃ J, NormAt O (A * Y) ((i : ℕ) + 1) i.2 J) :
    ∃ w : Equiv.Perm (Fin r), ∀ (k : ℕ) (hk : k ≤ r), NormAt O Y k hk (w ∘ Fin.castLE hk) := by
  refine GlobalTheory.T.exists_perm_normalized_minors O Y (fun k hk I' I => GlobalTheory.T.normalized_minor_extends O Y k hk I' I) fun k hk => ?_
  cases k with
  | zero => exact ⟨Fin.elim0, normAt_zero O Y _⟩
  | succ k =>
    obtain ⟨J, hJ⟩ := hs ⟨k, hk⟩
    exact exists_normAt O A N hA hN hNA Y _ hk J hJ
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
