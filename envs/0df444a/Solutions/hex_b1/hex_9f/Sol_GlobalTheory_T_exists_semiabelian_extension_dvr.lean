-- Prove2me | solution 1 for GlobalTheory.T.exists_semiabelian_extension_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:30:31.467366+00:00
-- url     : https://prove2.me/submissions/5a851256-1daa-4362-99ef-0222ad97892e

import Mathlib
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_8d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvrStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_84.hex_60.Thm_GlobalTheory_TraitUnif_exists_ext_pelUnif
import Theorems.hex_23.hex_d7.Thm_GlobalTheory_UnifAnyResidue_exists_ext_pelUnif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (χ : Sp W ⟶ Y.X), Set.range (jK W ≫ χ) ⊆ Set.range Y.j → ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : IsLocalRing W') (ι : W →+* W') (t' : SAB H (Sp W')) (_ : SABMap t' Y.t (spMap ι ≫ χ)) (_ : PELUnif (maximalIdeal W') t'), CDvr W' ∧ Function.Injective ι ∧ IsLocalHom ι := by
  first | exact @GlobalTheory.TraitUnif.exists_ext_pelUnif | exact GlobalTheory.TraitUnif.exists_ext_pelUnif | (intros; apply GlobalTheory.TraitUnif.exists_ext_pelUnif <;> assumption)
end _root_.GlobalTheory.T
