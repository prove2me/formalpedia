-- Prove2me | solution 1 for CompanionTheory.L3H.comm_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T05:03:38.384471+00:00
-- url     : https://prove2.me/submissions/55797043-db00-439e-95e0-c29a48a23da4

import Definitions.hex_17.hex_b3.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsDenFin
import Definitions.hex_3a.hex_9b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeA
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.UG Formalism.L2 CompanionTheory.Split CompanionTheory.HeckeA
noncomputable section
open CompanionTheory CompanionTheory.L3H
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
local notation3 "L⁺" => maximalRealSubfield L
variable {ρ : Representation ℂ (GQ L n) W} {J : Subgroup (Formalism.AUTREP.GAf L n)} {χ : J →* ℂˣ}
  {B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))} {s : SplitPlace L}
namespace CompanionTheory.L3H
theorem _root_.solution (s : SplitPlace L) : IsCommensurated (KL s n) := Final.GLintComm L⁺ s.v n
end CompanionTheory.L3H
