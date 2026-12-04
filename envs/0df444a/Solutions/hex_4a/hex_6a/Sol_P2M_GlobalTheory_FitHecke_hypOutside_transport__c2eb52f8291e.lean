-- Prove2me | solution 1 for P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:33:33.498351+00:00
-- url     : https://prove2.me/submissions/8094a072-6434-494e-8f49-3228fd2ac3b9

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution {μ μ' : D.what₂.Tup} {j j' : ℕ} (hμ : μ = μ') (hj : j = j')
    (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) (b1 : 1 ≤ j') (b2 : j' ≤ D.R.m)
    (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))) :
    NG.HypOutside (M μ j a1 a2).J (M μ j a1 a2).χ B → NG.HypOutside (M μ' j' b1 b2).J (M μ' j' b1 b2).χ B := by
  subst hμ; subst hj; exact id
end GlobalTheory.FitHecke
