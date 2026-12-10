-- Prove2me | solution 1 for GlobalTheory.ShFam.Descent.exists_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:49:06.122225+00:00
-- url     : https://prove2.me/submissions/22c87391-9f72-47ee-a5ce-8b32b06d22cf

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_cf.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromTestAndValLaws
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Definitions.hex_f3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAlgHomAlgebraicClosure
import Definitions.hex_1c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfLocallyFractionOnGenerisations
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegrallyClosedMvPolynomialOfFinite
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Theorems.hex_b9.hex_3c.Thm_GlobalTheory_ShFam_Descent_exists_wit
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ShFam_Descent_Wit_exists_val
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_Ex_GtValues_exists_val
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_e5.hex_7a.Thm_GlobalTheory_FlagTan_frMap_unique
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_38.hex_47.Thm_GlobalTheory_WitnessMove_exists_wit
import Theorems.hex_2c.hex_d8.Thm_GlobalTheory_ZH_TestVal_exists_val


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FlagTan
open GlobalTheory GlobalTheory.ShFam
open GlobalTheory.ShFam.Descent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
variable {σ : c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N} (Φ : FlagTor Z e U) (ex : Ix Dw → ℤ)
  (s : ∀ k, Fk (Φ.C k)) {T T' : Type} [CommRing T] [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {Φ ex s}
variable (hex : ex none = 0)
  (hs : ∀ k (y : (Φ.C k).Y.X), (Φ.C k).π y ∉ genBd Z → ((Φ.C k).LEx ex).RegularAt y (s k))
include hex hs
namespace GlobalTheory.ShFam.Descent
theorem _root_.solution (P : FrPt Xo c T) :
    ∃ W : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k], (T →ₐ[c.F] k) → k,
      ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] (φ : T →ₐ[c.F] k) (z : FrPt Xo c k), FrMap φ P z →
        Val Φ ex s z (W k φ) := by
  have : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] (φ : T →ₐ[c.F] k), ∃ v : k, ∀ z : FrPt Xo c k,
      FrMap φ P z → Val Φ ex s z v := fun k _ _ _ φ => by
    obtain ⟨z, hz⟩ := exists_frMap φ P
    obtain ⟨i, p, ⟨w⟩⟩ := exists_wit (Φ := Φ) z
    obtain ⟨v, hv⟩ := w.exists_val hex hs
    exact ⟨v, fun z' hz' => frMap_unique hz hz' ▸ hv⟩
  exact ⟨fun k _ _ _ φ => (this k φ).choose, fun k _ _ _ φ => (this k φ).choose_spec⟩
end GlobalTheory.ShFam.Descent
