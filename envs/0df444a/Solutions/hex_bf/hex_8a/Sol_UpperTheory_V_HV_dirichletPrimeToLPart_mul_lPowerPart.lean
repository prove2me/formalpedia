-- Prove2me | solution 1 for UpperTheory.V.HV.dirichletPrimeToLPart_mul_lPowerPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:01:11.310133+00:00
-- url     : https://prove2.me/submissions/fff7aa12-ebc8-4872-a3a3-84c3d64b54a9

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Theorems.hex_69.hex_93.Thm_UpperTheory_V_HV_lPrime_mul_lPart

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
variable {O : Type} [CommRing O] {N : ℕ}
namespace UpperTheory.V.HV
theorem _root_.solution (l : ℕ) (ψ : DirichletCharacter O N) : th0 l ψ * kap l ψ = ψ := lPrime_mul_lPart l ψ
end UpperTheory.V.HV
