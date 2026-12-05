-- Prove2me | solution 1 for GlobalTheory.T.coherent_extension_surjection_open
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:08.938675+00:00
-- url     : https://prove2.me/submissions/d6f5295b-9842-4d4a-a384-76a4604eb4e1

import Mathlib
import Definitions.hex_c0.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentExtensionSurjectionOpen
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_de.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentExtensionSurjectionOpenStatement
import Theorems.hex_7c.hex_6c.Thm_GlobalTheory_CompanionTheory_GE_Present_exists_coherent_epi_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
theorem solution : ∀ {X : Scheme.{0}} [IsNoetherian X] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ (O : X.Opens) (E : (O : Scheme.{0}).Modules), IsCoherent E → ∃ P : X.Modules, IsCoherent P ∧ ∃ f : P.restrict O.ι ⟶ E, Epi f := by
  first | exact @GlobalTheory.CompanionTheory.GE.Present.exists_coherent_epi_restrict | exact GlobalTheory.CompanionTheory.GE.Present.exists_coherent_epi_restrict | (intros; apply GlobalTheory.CompanionTheory.GE.Present.exists_coherent_epi_restrict <;> assumption)
