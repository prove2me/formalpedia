-- Prove2me | solution 1 for GlobalTheory.Orb.exists_cyclic_of_finite_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:29:51.593967+00:00
-- url     : https://prove2.me/submissions/306baba9-1cf3-45d7-b31d-d9bab8f2cc34

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {O : Type} [CommRing O] {r : ℕ}
namespace GlobalTheory.Orb
theorem _root_.solution (I : Ideal O) (hI : I ≤ (⊥ : Ideal O).jacobson) [Finite (O ⧸ I)]
    {g : Matrix (Fin r) (Fin r) O} (hg : IsRegSS g) : ∃ v, IsUnit (krylov g v).det := by
  obtain ⟨w, hw⟩ := exists_cyclic _ (hg.map (Ideal.Quotient.mk I))
  choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
  refine ⟨v, ?_⟩
  rw [show w = Ideal.Quotient.mk I ∘ v from funext fun i => (hv i).symm, ← krylov_map, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at hw
  have := isLocalHom_of_le_jacobson_bot I hI
  exact (isUnit_map_iff _ _).1 hw
end GlobalTheory.Orb
