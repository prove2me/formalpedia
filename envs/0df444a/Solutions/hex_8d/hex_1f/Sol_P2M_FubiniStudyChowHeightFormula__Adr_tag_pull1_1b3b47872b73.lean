-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_tag_pull1_1b3b47872b73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:39:42.387164+00:00
-- url     : https://prove2.me/submissions/190d4798-76cc-488f-b3d7-0c0f876ae0bf

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_63.hex_e3.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_AcycOfCoprod
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijective
import Definitions.hex_d9.hex_6c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_TagIso
import Theorems.hex_3b.hex_ee.Thm_P2M_FubiniStudyChowHeightFormula__Adr_restrict_pull1_4a1687440d9a
import Theorems.hex_11.hex_f2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_acyc_toSmall_fc562dc6d5e3
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_06.hex_5c.Thm_GlobalTheory_Cris_SmallDescent_pull1_bijective
import Theorems.hex_be.hex_3f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_qa1_7c8b1fea16fe
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
  {γ : DividedPowers I} {s : X ⟶ Sp R} {K : Type} {U : K → X.Opens}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (hcov : ⨆ k, U k = ⊤) (hinf : ∀ k l, ∃ m, U m = U k ⊓ U l) :
    Function.Bijective (CoefMap.restrict (O γ s) (Tag.forget γ s U)).pull1 := by
  have key : ⇑(CoefMap.restrict (O γ s) (Tag.forget γ s U)).pull1 =
      ⇑(CoefMap.restrict ((IsSmall γ s U).ι ⋙ O γ s) (toSmall γ s U)).pull1 ∘
        ⇑(CoefMap.restrict (O γ s) (IsSmall γ s U).ι).pull1 :=
    funext fun c => (restrict_pull1 (O γ s) (IsSmall γ s U).ι (toSmall γ s U) c).symm
  rw [key]
  exact (qa1 _ _ (fun T => acyc_toSmall hinf T)).comp
    (SmallDescent.pull1_bijective R I γ X s K U hcov)
end FubiniStudyChowHeightFormula₂.Adr
