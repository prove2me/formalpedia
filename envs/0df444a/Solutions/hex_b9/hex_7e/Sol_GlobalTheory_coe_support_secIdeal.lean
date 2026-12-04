-- Prove2me | solution 1 for GlobalTheory.coe_support_secIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:26.217291+00:00
-- url     : https://prove2.me/submissions/1c35b90e-fa47-4ec8-9ea6-c3d479902013

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_03.hex_ec.Thm_GlobalTheory_map_germ_ideal_secIdeal
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
namespace GlobalTheory
theorem _root_.solution (hL : L.IsLB) (s : L.Sec) :
    ((secIdeal hL s).support : Set X) = (nonzeroLocus s : Set X)ᶜ := by
  ext x
  obtain ⟨i, hi⟩ := exists_mem_chart hL x
  obtain ⟨V, hxV, hV⟩ := EffCartierData.exists_affine_le hi
  refine (ReciprocityTheory.AnForm.R.mem_support_iff_stalkId _ x).trans ?_
  rw [ReciprocityTheory.AnForm.R.ds_stalkId_eq_map _ V x hxV, map_germ_ideal_secIdeal hL s V hxV i hi, Ne,
    Ideal.span_singleton_eq_top, ← X.mem_basicOpen _ x hi, ← Cartier.mem_nonzeroLocus_iff s i hi]
  rfl
end GlobalTheory
