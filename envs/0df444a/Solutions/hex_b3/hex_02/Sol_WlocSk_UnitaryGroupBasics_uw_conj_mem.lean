-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.uw_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:12.400849+00:00
-- url     : https://prove2.me/submissions/a6abfa98-c95c-4923-8069-7ee60c4cad2b

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_e5.hex_ec.Thm_WlocSk_UnitaryGroupBasics_uw_block
import Theorems.hex_25.hex_90.Thm_WlocSk_UnitaryGroupBasics_uw_inv
import Theorems.hex_f3.hex_11.Thm_WlocSk_UnitaryGroupBasics_conj_col
import Theorems.hex_4e.hex_30.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_conj_col
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_ca.hex_30.Thm_WlocSk_UnitaryGroupBasics_nset_iff
import Theorems.hex_30.hex_2e.Thm_WlocSk_UnitaryGroupBasics_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}
namespace WlocSk.UnitaryGroupBasics
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ}
    {h m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r z) (hm : m ∈ Nset k r) : h⁻¹ * m * h ∈ Nset k r := by
  have hinv := uw_inv hh
  have hu := isUnit_of_uh hh.1
  have hm' := (nset_iff m).1 hm
  exact (nset_iff _).2 ⟨uh_mul (uh_mul hinv.1 hm'.1) hh.1,
    conj_col (uw_block hinv) (uw_block hh) (Matrix.nonsing_inv_mul _ hu) hm'.2⟩
end WlocSk.UnitaryGroupBasics
