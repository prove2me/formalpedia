-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.siegClause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:44.022956+00:00
-- url     : https://prove2.me/submissions/db382d59-f732-4d38-94af-e695010ddc14

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_c5.hex_43.Thm_GlobalTheory_Models_RankZero_siegel_zero
import Theorems.hex_bc.hex_74.Thm_GlobalTheory_card_torsion_abelianVariety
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
theorem _root_.solution (hD : D.p + D.q = 0) (hn : n.Prime) {J : ℕ} (hJ : 1 ≤ J) :
    SiegClause D (𝟙 (Sp (RZ H n (n ^ J)))) (Inhab.zeroTriple H _) (fun _ => 1) := by
  intro p hp hpn
  have hz := isIso_zeroTriple (H := H) (Sp (RZ H n (n ^ J)))
  obtain ⟨Ag, bas, e₁, e₂⟩ := siegel_zero (H := H) GlobalTheory.card_torsion_abelianVariety hD
    (g := Module.finrank ℚ E / 2 * (D.p + D.q)) (by rw [hD, mul_zero]) hp (Nat.one_lt_pow (by omega) hn.one_lt)
    (((Nat.coprime_primes hn hp).2 hpn.symm).pow_left J)
  exact ⟨Ag, bas, e₁, fun O _ _ z b _ _ _ T sT f tT ν levT hpb _ => e₂ O z T sT tT levT
    (MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) hpb (inferInstanceAs (IsIso (𝟙 _))))
    (MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) ν.cart.1 hz)⟩
end GlobalTheory.Models.RankZeroFamily
