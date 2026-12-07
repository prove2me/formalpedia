-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.unr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:42.536626+00:00
-- url     : https://prove2.me/submissions/a4e9397d-baa6-4c73-8bf3-85f88a540364

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
theorem _root_.solution {v : Pl} {μ κ : (Qv v)ˣ →* ℂˣ} (hμ : IsUnramifiedChar μ)
    (hκ : IsUnramifiedChar κ) : IsUnramifiedChar (μ * κ) := by
  intro u hu
  have h1 : μ u = 1 := hμ hu
  have h2 : κ u = 1 := hκ hu
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, h1, h2, one_mul]
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
