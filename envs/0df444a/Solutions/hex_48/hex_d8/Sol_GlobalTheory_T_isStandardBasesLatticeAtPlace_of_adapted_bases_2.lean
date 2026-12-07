-- Prove2me | solution 2 for GlobalTheory.T.isStandardBasesLatticeAtPlace_of_adapted_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:01.368784+00:00
-- url     : https://prove2.me/submissions/2a7a0a77-85ad-4667-a101-ed3f57dbc9d7

import Mathlib
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBasesStatement
import Theorems.hex_ca.hex_99.Thm_GlobalTheory_KerStd_stdBases_of_basR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E), L.FG → (∀ τ, GL3Columns.BasR D lam τ L ((P τ).map (tauEmb D lam τ))) → (∀ τ τ', Formalism.L2.Ker.ConjPr lam τ τ' → P τ' = Formalism.L2.Ker.dualM (P τ)) → StdBases D lam L P := by
  first | exact @GlobalTheory.KerStd.stdBases_of_basR | exact GlobalTheory.KerStd.stdBases_of_basR | (intros; apply GlobalTheory.KerStd.stdBases_of_basR <;> assumption)
end _root_.GlobalTheory.T
