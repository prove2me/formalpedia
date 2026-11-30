-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.val_algX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:15.211824+00:00
-- url     : https://prove2.me/submissions/859bf027-ac34-4bbe-b125-9bd3a2dc5645

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_appLE_top_spec
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution {R : Type} [CommRing R] [Algebra R Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {s : X ⟶ Spec (CommRingCat.of R)} (h : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R Ω)))
    (U : X.Opens) (hU : genPt ξ ∈ U) (r : R) : val ξ U hU (algX s U r) = algebraMap R Ω r := by
  have key : ∀ (g : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R))
      (_ : g = Spec.map (CommRingCat.ofHom (algebraMap R Ω))) (e),
      g.appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom (algebraMap R Ω) := by
    intro g hg e
    subst hg
    exact appLE_top_spec _ _
  have e2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ s.appLE ⊤ U (by simp) ≫
      ξ.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem ξ hU).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom = CommRingCat.ofHom (algebraMap R Ω) := by
    have e3 := Scheme.Hom.appLE_comp_appLE ξ s ⊤ U ⊤ (by simp)
      (Scheme.preimage_eq_top_of_closedPoint_mem ξ hU).ge
    rw [reassoc_of% e3, key _ h, Iso.inv_hom_id_assoc]
  exact congrArg (fun φ => φ.hom r) e2
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
