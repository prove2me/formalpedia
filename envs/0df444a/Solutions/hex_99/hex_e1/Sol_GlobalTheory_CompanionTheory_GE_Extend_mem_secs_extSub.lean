-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Extend.mem_secs_extSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:25.373757+00:00
-- url     : https://prove2.me/submissions/c10825d6-e2cf-4847-9c4b-a6c27083ad88

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
variable {X : Scheme.{0}} (O : X.Opens) {P : X.Modules} {E : (O : Scheme.{0}).Modules}
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution (f : P.restrict O.ι ⟶ E) (S : Subobject E) (V : X.Opens) (x : Γ(P, V)) :
    x ∈ secs (extSub O f S) V ↔ (extMap O f S).app V x = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    change ((kernelSubobject (extMap O f S)).arrow.app V ≫ (extMap O f S).app V) k = 0
    rw [← Scheme.Modules.Hom.comp_app, kernelSubobject_arrow_comp, Scheme.Modules.Hom.zero_app]
    rfl
  · intro hx
    obtain ⟨k, hk⟩ := kernel_ι_app_exact (extMap O f S) V x hx
    refine ⟨(kernelSubobjectIso (extMap O f S)).inv.app V k, ?_⟩
    rw [← hk, ← kernelSubobject_arrow' (extMap O f S)]
    rfl
end GlobalTheory.CompanionTheory.GE.Extend
