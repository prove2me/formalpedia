-- Prove2me | solution 1 for P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:59.907378+00:00
-- url     : https://prove2.me/submissions/cac31a23-197f-4acf-83fc-033183d8cc28

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_IsMulBy_mem_range_stalkLinear_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear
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
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
namespace GlobalTheory.IsMulBy
theorem _root_.solution (H : IsMulBy φ s) (i : L.ι) {x : X} (hx : x ∈ L.U i)
    (t : (F.presheaf.stalk x :)) :
    stalkLinear (cokernel.π φ) x t = 0 ↔ ∃ u, X.presheaf.germ _ x hx (s.f i) • u = t :=
  ((exact_iff_stalkLinear _).1 (ShortComplex.exact_cokernel φ) x t).trans
    (H.mem_range_stalkLinear_iff i hx t)
end GlobalTheory.IsMulBy
