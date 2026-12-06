-- Prove2me | solution 1 for GlobalTheory.SeriesTie.delU_eq_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:45:32.010479+00:00
-- url     : https://prove2.me/submissions/b81b3379-b050-48dd-8320-ace34055430f

import Mathlib
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_cc.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmQAdmissibleConjugatePairPlaces
import Theorems.hex_03.hex_3f.Thm_GlobalTheory_SeriesTie_delU_eq_coord
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_88.hex_28.Thm_GlobalTheory_SeriesTie_spread_coord
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.MainNotions.NAdm (TWSet AdmQ)
open GlobalTheory.UnivChar (IsUnivChar withUnivChar)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {Y : NExp D.R D.host D.what₂ D.LL0 N X} (hY : IsUnivChar Y) {i : X.Tw} {Q : Finset (Pl D.host.E)} {M : ℕ}
include hY
namespace GlobalTheory.SeriesTie
theorem _root_.solution (hQ : TWSet X i Q) {ch : Set (Pl D.host.E)} (hch : IsChoice ch) (σ : G D.host.E N.Om) :
    Multiplicative.toAdd (Y.delU i Q M σ) =
      spread Y i Q M ch fun P => Multiplicative.toAdd (coord Y i (admissibleConjugatePairPlaces X i Q M) M P.1 σ) :=
  funext fun v => (delU_eq_coord hY hQ σ v).trans (spread_coord Y i Q M hch σ v).symm
end GlobalTheory.SeriesTie
