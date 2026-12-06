-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Extend.qc_extSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:23.073838+00:00
-- url     : https://prove2.me/submissions/2e99471d-6e18-4d3f-aaab-faba695e9a21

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
import Theorems.hex_8f.hex_82.Thm_GlobalTheory_CompanionTheory_GE_Extend_isNoetherian_of_proper
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_6b.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_cokernel
import Theorems.hex_2d.hex_37.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_qcqs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens) {P : X.Modules}
    {E : (O : Scheme.{0}).Modules} [P.IsQuasicoherent] (hE : IsCoherent E)
    (f : P.restrict O.ι ⟶ E) (S : Subobject E) (hS : (S : (O : Scheme.{0}).Modules).IsQuasicoherent) :
    ((extSub O f S : Subobject P) : X.Modules).IsQuasicoherent := by
  haveI := hS
  haveI : IsNoetherian X := isNoetherian_of_proper (A := A)
  haveI := (isCoherent_cokernel S.arrow hE).1
  haveI := isQuasicoherent_pushforward_of_qcqs O.ι (cokernel S.arrow)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (kernelSubobjectIso (extMap O f S)).symm (isQuasicoherent_kernel _)
end GlobalTheory.CompanionTheory.GE.Extend
