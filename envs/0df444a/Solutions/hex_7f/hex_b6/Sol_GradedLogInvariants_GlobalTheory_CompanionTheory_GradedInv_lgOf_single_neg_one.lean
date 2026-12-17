-- Prove2me | solution 1 for GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.lgOf_single_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:47:06.750938+00:00
-- url     : https://prove2.me/submissions/f8b5374d-db34-4791-9c32-40f649bad9d3

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Theorems.hex_31.hex_75.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_log_val_inv
import Theorems.hex_49.hex_16.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_divOf_neg
import Theorems.hex_7e.hex_45.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_expo_single_neg_one
import Theorems.hex_41.hex_61.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_isEqn_prod
import Theorems.hex_ce.hex_aa.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_exists_lgOf_single
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GradedLogInvariants
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GradedLogInvariants.GlobalTheory GradedLogInvariants.GlobalTheory.CompanionTheory GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
namespace GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) (a : Sym E) (v : HeightOneSpectrum (𝓞 F)) (ε : TrueGeo.Ext v) (y : AlgPt Y.Y), lgOf Y (Finsupp.single a (-1)) v ε y = -lgOf Y (Finsupp.single a 1) v ε y + Real.log (ε.w (valAt y.1 (genAt (divOf Y (expo Dw (Finsupp.single a (-1)))) (below y.1) * genAt (divOf Y (expo Dw (Finsupp.single a 1))) (below y.1)))) := by
  intro E _ _ _ H Dw l Xo c O _ β Z F _ _ e Y a v ε y
  obtain ⟨S, hS⟩ := exists_lgOf_single Y a v ε y
  have hex := expo_single_neg_one (Dw := Dw) a
  have hD : divOf Y (expo Dw (Finsupp.single a (-1))) = -divOf Y (expo Dw (Finsupp.single a 1)) := by
    rw [hex, divOf_neg]
  have hT := isEqn_prod Y (below y.1) (expo Dw (Finsupp.single a 1))
  have key := log_val_inv _ _ hD y _ hT ε
  have hinv : (∏ z : Letter Dw, (Y.gr_spec (below y.1)).choose_spec.choose_spec.choose z.1 z.2 ^
      expo Dw (Finsupp.single a (-1)) z) = (∏ z : Letter Dw, (Y.gr_spec (below y.1)).choose_spec.choose_spec.choose z.1 z.2 ^
      expo Dw (Finsupp.single a 1) z)⁻¹ := by
    rw [hex, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  rw [hS (-1), hS 1, hinv, key]
  push_cast
  ring
end GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv
