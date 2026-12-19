-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.Fresh.ordI_asIdeal_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T14:42:21.615077+00:00
-- url     : https://prove2.me/submissions/ce0232d9-8c05-4812-8216-77afcd6acae1

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.Fresh
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.HilbertEisensteinWeightOne.Fresh
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) : ordI w w.asIdeal = 1 := by
  unfold ordI
  exact Associates.count_self w.associates_irreducible
end UpperTheory.HilbertEisensteinWeightOne.Fresh
