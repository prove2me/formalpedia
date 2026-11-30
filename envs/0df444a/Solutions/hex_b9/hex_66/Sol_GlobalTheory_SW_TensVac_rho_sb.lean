-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.rho_sb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:40.766417+00:00
-- url     : https://prove2.me/submissions/1eae2f28-8a0c-4416-b1eb-1d6b37c21e32

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.TensVac
theorem _root_.solution (y : Matrix (Fin n) (Fin r) E) {φ : TF n g} (hφ : IsSB φ) :
    IsSB (epsW X w y • heisG X bas y φ) := sb_smul _ (laws idx hs hn y hφ).1
end GlobalTheory.SW.TensVac
