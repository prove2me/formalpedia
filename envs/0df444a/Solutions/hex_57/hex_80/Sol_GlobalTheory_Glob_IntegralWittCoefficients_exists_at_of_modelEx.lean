-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.exists_at_of_modelEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:32.422172+00:00
-- url     : https://prove2.me/submissions/b2a4cf6d-5a03-4b3d-8586-94f5b8cf5dd9

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_2f.hex_f5.Thm_GlobalTheory_Glob_IntegralWittCoefficients_exists_at_of_model
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients
namespace GlobalTheory.Glob.IntegralWittCoefficients
theorem _root_.solution (D : D7) (hM : GL3Theta.modelEx D) (p : ℕ) [Fact p.Prime]
    (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (h1 : IsCurveIdeal D cc)
    (h2 : Nat.Coprime (Ideal.absNorm cc) p) (h3 : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    ∃ g : G1 p, g.lam = lam ∧ At D cc δ g :=
  exists_at_of_model D p lam cc δ h1 h2 h3 (hM p lam cc δ h1 h2 h3).1
end GlobalTheory.Glob.IntegralWittCoefficients
