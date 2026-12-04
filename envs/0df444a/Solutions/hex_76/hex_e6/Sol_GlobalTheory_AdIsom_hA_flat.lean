-- Prove2me | solution 1 for GlobalTheory.AdIsom.hA_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:56:40.807177+00:00
-- url     : https://prove2.me/submissions/f9ce37c1-91bb-4c2d-b34a-ff2ab4b51cba

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Theorems.hex_d9.hex_da.Thm_GlobalTheory_AdIsom_hA_mA_mA
import Theorems.hex_52.hex_6d.Thm_GlobalTheory_AdIsom_hA_mA_vA
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9f.hex_58.Thm_GlobalTheory_AdIsom_cjA_hA
import Theorems.hex_9c.hex_c7.Thm_GlobalTheory_AdIsom_hA_add_left
import Theorems.hex_16.hex_90.Thm_GlobalTheory_AdIsom_hA_add_right
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_7c.hex_45.Thm_GlobalTheory_AdIsom_hA_vA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {u : D.what₂.Word}
namespace GlobalTheory.AdIsom
theorem _root_.solution (h : IsLine Y X ι z u) (x x' : Fin X.rank → EAf D) (a a' : EAf D) :
    hA Y (mA Y X ι *ᵥ x + a • vA Y z) (mA Y X ι *ᵥ x' + a' • vA Y z) = hA X x x' - a * cjA D a' * inc D (Tu D u) := by
  have h1 : hA Y (vA Y z) (mA Y X ι *ᵥ x') = 0 := by rw [← cjA_hA, hA_mA_vA h, RingHom.map_zero]
  rw [hA_add_left, hA_add_right, hA_add_right, hA_smul_left, hA_smul_left, hA_smul_right, hA_smul_right,
    hA_mA_mA h.1, hA_mA_vA h, h1, hA_vA, h.2.2, RingHom.map_neg]
  ring
end GlobalTheory.AdIsom
