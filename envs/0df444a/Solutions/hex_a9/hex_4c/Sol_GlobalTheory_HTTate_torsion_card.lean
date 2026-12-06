-- Prove2me | solution 1 for GlobalTheory.HTTate.torsion_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:22.713265+00:00
-- url     : https://prove2.me/submissions/8e24b046-6a99-4b54-aab1-d8ca4e703447

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_fb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosed
import Definitions.hex_6f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTateIsoOfPeriods
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ca.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPTateSimilitudeComplexTorus
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_de.hex_73.Thm_GlobalTheory_FinEt_card_points_eq_finrank
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_SepClosedTorsion_isUnit_natCast_top
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTTate
namespace GlobalTheory.HTTate
theorem _root_.solution (A : Over (Sp ℂ)) [GrpObj A] (hA : IsAbelianScheme A) {n : ℕ} (hn : 0 < n) {K : Type} [Field K]
    [IsSepClosed K] (t : Sp K ⟶ Sp ℂ) (z : Sp K) :
    Finite {x : Over.mk t ⟶ A // x ^ n = 1} ∧
      Nat.card {x : Over.mk t ⟶ A // x ^ n = 1} = (torsion A n).hom.finrank (t z) := by
  have hu : IsUnit (n : Γ(Sp ℂ, ⊤)) := GlobalTheory.SepClosedTorsion.isUnit_natCast_top (by exact_mod_cast hn.ne')
  obtain ⟨-, hfin, het⟩ := GlobalTheory.GrpTangent.finiteEtale_mulN_torsion A (hG := hA) hu
  let e2 : (Over.mk t ⟶ torsion A n) ≃ {x : Sp K ⟶ (torsion A n).left // x ≫ (torsion A n).hom = t} :=
    { toFun := fun y => ⟨y.left, Over.w y⟩
      invFun := fun x => Over.homMk x.1 x.2
      left_inv := fun y => Over.OverMorphism.ext rfl
      right_inv := fun x => rfl }
  let e : {x : Over.mk t ⟶ A // x ^ n = 1} ≃ {x : Sp K ⟶ (torsion A n).left // x ≫ (torsion A n).hom = t} :=
    (GlobalTheory.TorsionUnram.torsionEquiv A n (Over.mk t)).symm.trans e2
  obtain ⟨h1, h2⟩ := GlobalTheory.FinEt.card_points_eq_finrank (torsion A n).hom t z
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans h2⟩
end GlobalTheory.HTTate
