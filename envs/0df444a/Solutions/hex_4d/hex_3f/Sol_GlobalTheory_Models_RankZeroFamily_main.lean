-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:45:00.495604+00:00
-- url     : https://prove2.me/submissions/77588fcb-896e-4cf0-8a04-c04d0895730c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_eb.hex_9b.Thm_GlobalTheory_Models_RankZeroFamily_famCore
import Theorems.hex_7e.hex_95.Thm_GlobalTheory_Models_RankZeroFamily_siegClause
import Theorems.hex_cc.hex_33.Thm_GlobalTheory_Models_RankZeroFamily_siegRep
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZeroFamily
open RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}
namespace GlobalTheory.Models.RankZeroFamily
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n J : ℕ), D.p + D.q = 0 → AuxiliaryInertOddPrime H n → 1 ≤ J → FamCore D (𝟙 (Sp (RZ H n (n ^ J)))) (Inhab.zeroTriple H _) (fun _ => 1) ∧ SiegClause D (𝟙 (Sp (RZ H n (n ^ J)))) (Inhab.zeroTriple H _) (fun _ => 1) ∧ ∀ p : ℕ, p.Prime → p ≠ n → ∃ Ag : SiegelFamily 0 p (n ^ J), SiegRep Ag :=
  fun _ _ _ _ _ _ _ _ _ J hD hn hJ => ⟨famCore hD _ _, siegClause hD hn.1 hJ, fun _ hp hpn =>
    ⟨_, siegRep hp (Nat.one_lt_pow (by omega) hn.1.one_lt) (((Nat.coprime_primes hn.1 hp).2 hpn.symm).pow_left J)⟩⟩
end GlobalTheory.Models.RankZeroFamily
