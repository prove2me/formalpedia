-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:01.99793+00:00
-- url     : https://prove2.me/submissions/1682d346-f798-48ee-b18b-77ad3bde73c5

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376
import Theorems.hex_37.hex_6e.Thm_P2M_GlobalTheory_FunObj_Comparison__coord_mem_cosetSet_a00fa7bfd1a3
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_4d.hex_0c.Thm_P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc} (B : Frames G) (t : T) (w : Pl D.host.E)
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) {e : AE D} (he : IsIdemSum e G.pl.W0) {i : ℕ} (hi : i < D.R.m)
    (κ : G.CosAt i) {x : Mx D (G.V (.grid i 0)).rank (G.V (.grid (i + 1) 0)).rank} (hx : IsHalf e x) :
    x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0, B.coord t w (X := (i, 0)) (Y := (i + 1, 0)) ⟨hi.le, Nat.zero_le _⟩ ⟨hi, Nat.zero_le _⟩
      (x.map (cpt (D := D) w ∘ toEAf D)) ∈ cosetSet t w B hi κ :=
  (mem_cosSet_iff G (B.isFrame_β hL hi (Nat.zero_le _)) (B.isFrame_β hL hi.le (Nat.zero_le _)) he κ hx).trans
    (forall₂_congr fun w _ => (coord_mem_cosetSet B t w hi κ (x.map (toEAf D))).symm)
end GlobalTheory.FunObj.Comparison₂
