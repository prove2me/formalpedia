-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdThetaBound.eq_sph_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:00.451691+00:00
-- url     : https://prove2.me/submissions/47eb0048-d7d3-41b9-a707-c2dde4956b1c

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticResidueCardStatement
import Definitions.hex_89.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaDiagBound
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_CompanionTheory_DualHol_TemperedBoundGL2_span
import Theorems.hex_35.hex_68.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdThetaBound
namespace GlobalTheory.CompanionTheory.StdThetaBound
theorem _root_.solution {v : Pl} (W' : GL (Fin 2) (Qv v) → ℂ) (hs : SphN W') (y : Fin 2 → ℂˣ)
    (hm : W' ∈ Submodule.span ℂ {f : GL (Fin 2) (Qv v) → ℂ | ∃ h : GL (Fin 2) (Qv v),
      f = fun g => Spherical.sphericalWhittaker (Circle.coeHom.compAddChar (GP.psiF v)⁻¹) y (g * h)})
    (g : GL (Fin 2) (Qv v)) :
    W' g = Spherical.sphericalWhittaker (Circle.coeHom.compAddChar (GP.psiF v)⁻¹) y g := by
  have hψ : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
  have hχ : IsStd (GP.psiF v)⁻¹ :=
    (GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hψ).1
  obtain ⟨-, h1, h2⟩ := GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hχ
  have := GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker (Qv v) 2 _ h1 h2 y W' hm
    (fun g k hk => hs.1 k hk g) g
  rwa [hs.2, one_mul] at this
end GlobalTheory.CompanionTheory.StdThetaBound
