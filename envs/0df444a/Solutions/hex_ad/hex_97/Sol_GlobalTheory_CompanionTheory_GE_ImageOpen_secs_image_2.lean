-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.ImageOpen.secs_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:00.053624+00:00
-- url     : https://prove2.me/submissions/acb8d948-32b4-46a7-82e5-e92d97001970

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_secs_mk
import Theorems.hex_98.hex_29.Thm_GlobalTheory_QCoh_app_surjective_of_epi_of_isAffineOpen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ImageOpen
namespace GlobalTheory.CompanionTheory.GE.ImageOpen
theorem _root_.solution {X : Scheme.{0}} {F E : X.Modules} [F.IsQuasicoherent]
    [E.IsQuasicoherent] (g : F ⟶ E) (W : X.Opens) (hW : IsAffineOpen W) :
    secs (Subobject.mk (kernel.ι (cokernel.π g))) W = Set.range (g.app W) := by
  rw [secs_mk]
  haveI := isQuasicoherent_kernel (cokernel.π g)
  have hs : Function.Surjective ((Abelian.factorThruImage g).app W) :=
    GlobalTheory.QCoh.app_surjective_of_epi_of_isAffineOpen (Abelian.factorThruImage g) hW
  have h : ∀ y, (kernel.ι (cokernel.π g)).app W ((Abelian.factorThruImage g).app W y) =
      g.app W y := fun y => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    exact congrArg (fun φ : F ⟶ E => φ.app W y) (Abelian.image.fac g)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨y, (h y).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Abelian.factorThruImage g).app W x, h x⟩
end GlobalTheory.CompanionTheory.GE.ImageOpen
