-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.intG_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:26:34.487311+00:00
-- url     : https://prove2.me/submissions/a2fad54f-97b9-4d36-9b99-64d00f2079b1

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_66.hex_40.Thm_GlobalTheory_NormSum_VacInt_eps_mem
import Theorems.hex_2f.hex_fb.Thm_GlobalTheory_NormSum_VacInt_one_entry_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (D : D7) {N : ℕ} (P : ℕ → Prop) {g : GA D N} (hg : IntG D (g : GL (Fin N) (AE D))) :
    IntG D (part D P g : GL (Fin N) (AE D)) := fun i j =>
  ⟨add_mem (mul_mem (eps_mem P) (hg i j).1) (mul_mem (sub_mem (one_mem _) (eps_mem P)) (one_entry_mem _ i j)),
    add_mem (mul_mem (eps_mem P) (hg i j).2) (mul_mem (sub_mem (one_mem _) (eps_mem P)) (one_entry_mem _ i j))⟩
end GlobalTheory.NormSum.VacInt
