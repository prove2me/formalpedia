-- Prove2me | solution 1 for GlobalTheory.SupEq.exists_chi_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:54.16215+00:00
-- url     : https://prove2.me/submissions/25ef0c13-a0be-4417-847e-4ade79cbbfec

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedFormSupLatticeFullGroupStableOfEqRational
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SupEq
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (S : NX.RatDat tw)
open NX
namespace GlobalTheory.SupEq
theorem _root_.solution [Finite S.G] (i : tw.Tw) (b : Bool) (j : ℕ) (hχ : ChiInLL0 S j) (g : S.G) :
    ∃ o : tw.O i, algebraMap (tw.O i) (FractionRing (tw.O i)) o = ((readLL0 S i b (chiL S j hχ g))⁻¹ : KB S i b) := by
  have hn : 0 < orderOf g := orderOf_pos g
  have h1 : chiL S j hχ g ^ orderOf g = 1 := by
    apply Subtype.ext
    change (((S.A j).chi g : what₂.LLˣ) : what₂.LL) ^ orderOf g = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  let x : FractionRing (tw.O i) := ((readLL0 S i b (chiL S j hχ g))⁻¹ : KB S i b)
  have h2 : x ^ orderOf g = 1 := by
    change ((readLL0 S i b (chiL S j hχ g))⁻¹ : KB S i b) ^ orderOf g = 1
    rw [inv_pow, ← map_pow, h1, map_one, inv_one]
  have h3 : IsIntegral (tw.O i) x := IsIntegral.of_pow hn (by rw [h2]; exact isIntegral_one)
  exact IsIntegrallyClosed.isIntegral_iff.1 h3
end GlobalTheory.SupEq
