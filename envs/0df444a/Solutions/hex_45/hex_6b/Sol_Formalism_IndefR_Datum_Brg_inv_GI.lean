-- Prove2me | solution 1 for Formalism.IndefR.Datum.Brg.inv_GI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:40.710193+00:00
-- url     : https://prove2.me/submissions/112bac63-3ea9-4f3f-8131-df9219ecbd57

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Theorems.hex_40.hex_04.Thm_Formalism_IndefR_Datum_Brg_inv_gen
import Theorems.hex_2a.hex_3b.Thm_Formalism_IndefR_Datum_Brg_GG_GI
import Theorems.hex_68.hex_1b.Thm_Formalism_IndefR_Datum_Brg_GI_GG
import Theorems.hex_0f.hex_36.Thm_Formalism_IndefR_Datum_Brg_mt_mul_inv
import Theorems.hex_e9.hex_a2.Thm_Formalism_L2_Theta_mt_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Datum.Brg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Datum.Brg
theorem _root_.solution (S : HSp D) (g : GA D S) :
    Formalism.L2.Theta.mt S g⁻¹ * GI S = GI S * ((Formalism.L2.Theta.mt S g).map (cA D))ᵀ :=
  inv_gen (cA D) (GG S) (GI S) _ _ (GI_GG S) (GG_GI S) (mt_mul_inv S g) (mt_rel S g)
end Formalism.IndefR.Datum.Brg
