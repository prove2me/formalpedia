-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.kum_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:36.957992+00:00
-- url     : https://prove2.me/submissions/8b4ab78e-4a65-4c97-b8b1-1ce38478ffca

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_84.hex_cc.Thm_GlobalTheory_K5_TopGeo_fix_zeta
import Theorems.hex_66.hex_e8.Thm_GlobalTheory_K5_TopGeo_zpow_val
import Theorems.hex_5b.hex_df.Thm_GlobalTheory_K5_TopGeo_kum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution (T : Tower p Ω) {k : ℕ} {κ : Gal p Ω → ZMod (p ^ k)}
    (hκ : IsKum T k (Ggeo p Ω) (T.qq k) κ) {g h : Gal p Ω} (hg : g ∈ Ggeo p Ω) (hh : h ∈ Ggeo p Ω) :
    κ (g * h) = κ g + κ h := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply kum_eq T hκ (mul_mem hg hh)
  rw [AlgEquiv.mul_apply, hκ h hh, map_mul, map_pow, fix_zeta T k hg, hκ g hg]
  have : (κ g + κ h) = (((κ g).val + (κ h).val : ℕ) : ZMod (p ^ k)) := by
    push_cast [ZMod.natCast_zmod_val]; rfl
  rw [this, zpow_val, pow_add]
  ring
end GlobalTheory.K5.TopGeo
