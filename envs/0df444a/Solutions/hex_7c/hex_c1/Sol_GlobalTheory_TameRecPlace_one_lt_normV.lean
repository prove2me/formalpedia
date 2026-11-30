-- Prove2me | solution 1 for GlobalTheory.TameRecPlace.one_lt_normV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:04:49.882189+00:00
-- url     : https://prove2.me/submissions/52dfc313-bcc7-4e31-97be-10ee12e48cb3

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameEisensteinExtensionUniqueTotallyRamifiedPlac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TameRecPlace
namespace GlobalTheory.TameRecPlace
theorem _root_.solution {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) : 1 < normV v := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card
end GlobalTheory.TameRecPlace
