-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.dimV_eq_fdegHC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:02.11915+00:00
-- url     : https://prove2.me/submissions/6dde1c91-71ad-454a-aa50-4b2d5a412841

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Theorems.hex_d6.hex_97.Thm_Formalism_MainNotions_StandardLattice_prod_gap_eq_facProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {n : ℕ} (lam : Fin n → ℝ) (h : StrictAnti lam) :
    dimV lam = Formalism.QuantumDeterminants.fdegHC lam := by
  unfold dimV Formalism.QuantumDeterminants.fdegHC vand
  rw [prod_gap_eq_facProd]
  congr 1
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b hb => ?_
  have hab : a < b := (Finset.mem_filter.1 hb).2
  rw [abs_of_pos (sub_pos.2 (h hab))]
end Formalism.MainNotions.StandardLattice
