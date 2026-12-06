-- Prove2me | solution 2 for GlobalTheory.ThetaConst.halfPt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:16.536907+00:00
-- url     : https://prove2.me/submissions/b29b827f-1b37-4e5a-bffb-fbbb4c175ea1

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_f4.hex_31.Thm_GlobalTheory_ThetaConst_levPt_add
import Theorems.hex_45.hex_c1.Thm_GlobalTheory_ThetaConst_levPt_pow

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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ThetaConst
theorem _root_.solution {k : ℕ} (hk : k ∣ l.M) {S : Type} [CommRing S] (x0 : Sp S ⟶ Xo.X) {a b : Dw.La}
    (h : Dw.ModN k (a - b)) : halfPt Xo k x0 a = halfPt Xo k x0 b := by
  obtain ⟨d, hd⟩ := h
  let f : Dw.La →+ Additive (ptO Xo x0 ⟶ Xo.univ.t.G) :=
    AddMonoidHom.mk' (fun q => Additive.ofMul (levPt Xo x0 q)) fun a b => congrArg Additive.ofMul (levPt_add Xo x0 a b)
  have h1 : levPt Xo x0 (k • d) = levPt Xo x0 d ^ k := congrArg Additive.toMul (map_nsmul f k d)
  rw [sub_eq_iff_eq_add.1 hd, halfPt, halfPt, levPt_add, mul_pow, h1, ← pow_mul, Nat.mul_div_cancel' hk, levPt_pow,
    _root_.one_mul]
end GlobalTheory.ThetaConst
