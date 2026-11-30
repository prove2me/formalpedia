-- Prove2me | solution 1 for UpperTheory.V.HV.Host.d_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:01.829902+00:00
-- url     : https://prove2.me/submissions/e59574a1-cb5c-47b2-9e63-55adc918f3aa

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base UpperTheory.Top
open UpperTheory UpperTheory.V UpperTheory.V.HV
attribute [instance] Coef.dvr Coef.fin
open UpperTheory.V.HV.Host
variable (h : Host)
namespace UpperTheory.V.HV.Host
theorem _root_.solution : h.d % 4 = 3 := by
  obtain ⟨-, -, -, h16, -⟩ := h.pair
  omega
end UpperTheory.V.HV.Host
