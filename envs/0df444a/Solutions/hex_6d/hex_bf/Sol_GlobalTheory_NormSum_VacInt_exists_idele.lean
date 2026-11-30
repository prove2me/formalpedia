-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.exists_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:27.392605+00:00
-- url     : https://prove2.me/submissions/812c89bb-9d9b-41e7-9dbe-6d5009eca9d0

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_f7.hex_e6.Thm_GlobalTheory_NormSum_VacInt_hilbert90_integral_ideles_of_moved_primes
import Theorems.hex_52.hex_1a.Thm_GlobalTheory_NormSum_VacInt_det_cutM
import Theorems.hex_0a.hex_99.Thm_GlobalTheory_NormSum_VacInt_det_mem
import Theorems.hex_cf.hex_20.Thm_GlobalTheory_NormSum_VacInt_conj_mul_self
import Theorems.hex_06.hex_3b.Thm_GlobalTheory_NormSum_VacInt_conj_smul_ne
import Theorems.hex_5f.hex_e4.Thm_GlobalTheory_NormSum_VacInt_zeroAt_eps_mul
import Theorems.hex_79.hex_d8.Thm_GlobalTheory_NormSum_VacInt_intG_part
import Theorems.hex_d2.hex_07.Thm_GlobalTheory_NormSum_VacInt_det_mul_sg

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
theorem _root_.solution (D : D7) {N : ℕ} {k : GA D N} (hk : IntG D (k : GL (Fin N) (AE D))) :
    ∃ x : (AE D)ˣ, IntU D x ∧ (∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x : AE D) - 1)) ∧
      x = Matrix.GeneralLinearGroup.det (part D (fun q => ¬ InertQ D q) k : GL (Fin N) (AE D)) * sgU D x := by
  obtain ⟨x, h1, h2, h3, y, -, h4⟩ := hilbert90_integral_ideles_of_moved_primes D.host.conj (conj_mul_self D) (fun q => ¬ InertQ D q)
    (fun q hq h => conj_smul_ne D hq h) (det_mem _ fun i j => (intG_part D (fun q => ¬ InertQ D q) hk i j).1)
    (det_mul_sg D _) (det_cutM _ _ _)
  refine ⟨x, ⟨h1, h2⟩, fun q hq h => ?_, Units.ext h3⟩
  rw [h4]
  exact zeroAt_eps_mul D _ hq (not_not.2 h) y
end GlobalTheory.NormSum.VacInt
