-- Prove2me | solution 1 for GlobalTheory.TwFinGL.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:03.678707+00:00
-- url     : https://prove2.me/submissions/375072bb-700a-4c0c-9460-603e0d2fb5db

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_0d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigKQMemIntKQ
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariantStatement
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecompositionStatement
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecompositionStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
import Definitions.hex_ce.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpenStatement
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNorm
import Theorems.hex_d0.hex_bc.Thm_GlobalTheory_TwFinGL_twFin_generic
import Theorems.hex_9b.hex_33.Thm_GlobalTheory_HeckeP_Kres_commensurable
import Theorems.hex_6e.hex_1b.Thm_GlobalTheory_LKRes_sigRes_iterate_eq_self
import Theorems.hex_96.hex_97.Thm_GlobalTheory_LKRes_sigRes_mem_Kres
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_T_centralizer_finitely_generated_mod_open
import Theorems.hex_92.hex_80.Thm_GlobalTheory_T_separable_centralizer_commutative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFinGL
namespace GlobalTheory.TwFinGL
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (n r : ℕ), 0 < r → ∀ δ : GL (Fin n) (KQ p K r), (nrmRes p K n r δ).val.charpoly.Separable → GlobalTheory.TwFin.TwFin (sigRes p K n r) (Kres p K n r) δ (nrmRes p K n r δ) := by
  intro p _ K hK n r hr δ hsep
  haveI := hK
  exact twFin_generic (sigRes p K n r) (Kres p K n r) δ r hr (sigRes_iterate_eq_self p K n r hr)
    (sigRes_mem_Kres p K n r) (fun g => GlobalTheory.HeckeP.Kres_commensurable p K n r hr g)
    (GlobalTheory.T.separable_centralizer_commutative p K hK n r hr _ hsep) (GlobalTheory.T.centralizer_finitely_generated_mod_open p K hK n r hr _ hsep)
end GlobalTheory.TwFinGL
