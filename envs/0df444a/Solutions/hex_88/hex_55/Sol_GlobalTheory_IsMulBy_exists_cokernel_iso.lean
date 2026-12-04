-- Prove2me | solution 1 for GlobalTheory.IsMulBy.exists_cokernel_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:03.247177+00:00
-- url     : https://prove2.me/submissions/a945455b-1347-4b0c-82ec-4e23600fa242

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_QCoh_epi_iff_forall_affine
import Theorems.hex_76.hex_94.Thm_GlobalTheory_QCoh_exact_iff_forall_affine
import Theorems.hex_d9.hex_b1.Thm_GlobalTheory_QCoh_hom_eq_zero_iff_affineCover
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
namespace IsMulBy
theorem _root_.solution [F.IsQuasicoherent] [G.IsQuasicoherent] {φ : G ⟶ F} {s : L.Sec}
    (H : IsMulBy φ s) (hL : L.IsLB) {E : X.Modules} [E.IsQuasicoherent] (η : F ⟶ E)
    (h : ∀ W : X.affineOpens, Function.Surjective (η.app W.1) ∧
      LinearMap.ker (appLinear η W.1) = (secIdeal hL s).ideal W • ⊤) :
    ∃ e : cokernel φ ≅ E, cokernel.π φ ≫ e.hom = η := by
  have key : ∀ W : X.Opens, IsAffineOpen W → Function.Exact (φ.app W) (η.app W) := fun W hW t =>
    (SetLike.ext_iff.1 ((h ⟨W, hW⟩).2.trans (H.ker_π_app hL ⟨W, hW⟩).symm) t).trans
      (exact_cokernel_π_app φ hW t)
  have w : φ ≫ η = 0 := (hom_eq_zero_iff_affineCover (fun W : X.affineOpens => W.1)
    (iSup_affineOpens_eq_top X) (fun W => W.2) _).2 fun W t => (key W.1 W.2).apply_apply_eq_zero t
  have hS : (ShortComplex.mk φ η w).Exact := (exact_iff_forall_affine _).2 key
  have : Epi (ShortComplex.mk φ η w).g := (epi_iff_forall_affine η).2 fun W hW => (h ⟨W, hW⟩).1
  exact ⟨(cokernelIsCokernel φ).coconePointUniqueUpToIso hS.gIsCokernel,
    (cokernelIsCokernel φ).comp_coconePointUniqueUpToIso_hom hS.gIsCokernel .one⟩
end IsMulBy
end GlobalTheory
