-- Prove2me | solution 1 for GlobalTheory.PDivGroup.SemiHom.primLie_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:40:12.636953+00:00
-- url     : https://prove2.me/submissions/c52cab34-eacc-4421-a8c5-49edb05bcd8f

import Mathlib
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_14.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycleStatement
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackMulPOfPTorsionInvariantStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryTranslationInvariantPTorsionStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSymmetricCocyclesOfPullbackMulPStatement
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionAdditiveFnPDivGroupStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulPStatement
import Definitions.hex_36.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionCartierDualTangentBijectiveStatement
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZeroStatement
import Definitions.hex_2c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionsFlatBaseChangeBijectiveStatement
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveSemilinearLiftBaseChangeBijectiveStatement
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Theorems.hex_dd.hex_08.Thm_GlobalTheory_PDivGroup_primLie_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G H : PDivGroup p R}
variable [Fact p.Prime] (G)
variable {G}
variable (G)
variable {G}
omit [Fact p.Prime]
namespace GlobalTheory.PDivGroup
namespace SemiHom
theorem _root_.solution {σ : R →+* R'} {G' : PDivGroup p R'} (s : SemiHom σ G' G)
    (t : SemiHom σ G'.dual G.dual)
    (h : ∀ (φ : CartierDual R (G.A 1)) (a : G.A 1),
      (show CartierDual R' (G'.A 1) from t.app 1 φ) (s.app 1 a) = σ (φ a))
    (b : LinearMap.ker (cobOne R (G.A 1))) (w : G.dual.omega) :
    G'.primLie ((s.app 1).prim b) (t.omega w) = σ (G.primLie b w) := by
  obtain ⟨φ, hφ⟩ := AugCot.d_surjective _ (w.1 1)
  rw [G.primLie_apply b w φ hφ.symm, G'.primLie_apply _ _ (t.app 1 φ)
    (by rw [SemiHom.omega_val, ← hφ]; exact SemiBialgHom.cot_d _ _)]
  exact h φ b.1
end SemiHom
end GlobalTheory.PDivGroup
