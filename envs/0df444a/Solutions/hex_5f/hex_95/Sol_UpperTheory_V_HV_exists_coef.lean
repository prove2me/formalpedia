-- Prove2me | solution 1 for UpperTheory.V.HV.exists_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:02.269057+00:00
-- url     : https://prove2.me/submissions/cf2978b3-01b2-4057-bca8-40fa16591879

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Theorems.hex_c1.hex_b6.Thm_UpperTheory_V_Base_existsO
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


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
namespace UpperTheory.V.HV
theorem _root_.solution (l : ℕ) [Fact l.Prime] (n : ℕ) [NeZero n] : ∃ c : Coef l, HasEnoughRootsOfUnity c.O n := by
  obtain ⟨O, a, b, c⟩ := existsO l n
  exact ⟨⟨O, a, b⟩, c⟩
end UpperTheory.V.HV
