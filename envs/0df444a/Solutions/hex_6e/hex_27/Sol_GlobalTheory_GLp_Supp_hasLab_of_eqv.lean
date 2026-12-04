-- Prove2me | solution 1 for GlobalTheory.GLp.Supp.hasLab_of_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:13.044723+00:00
-- url     : https://prove2.me/submissions/ee93177b-09d5-49a2-a979-872e12f8457d

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLaws
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Theorems.hex_00.hex_76.Thm_GlobalTheory_GLp_Supp_alg_apply
import Theorems.hex_3a.hex_f5.Thm_GlobalTheory_GLp_Model_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_61.hex_5f.Thm_GlobalTheory_GLp_OneLabel_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_7e.hex_c7.Thm_GlobalTheory_GLp_ParInd_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_25.hex_03.Thm_GlobalTheory_GLp_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_bf.hex_a3.Thm_GlobalTheory_GLp_red_invFun
import Theorems.hex_ec.hex_5b.Thm_GlobalTheory_GLq_Opp_comp_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Supp
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.GLp.Supp
theorem _root_.solution (L : LabelDatum g) {n : ℕ} (π : Representation ℂ (GL (Fin n) ℚ_[g]) V)
    (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W) (i : Gn g a →* Gn g n) (T : fixK1 π →ₗ[ℂ] W)
    (h : ∀ x u, T (repK π (i (red g a x)) u) = σ (inc g a x) (T u)) (f : (ZMod g)[X]) (u : fixK1 π)
    (hne : T ((repK π).asAlgebraHom (mapDomainAlgHom ℂ ℂ i (eSerC L a f)) u) ≠ 0) : HasLab L σ f := by
  refine ⟨T u, (mem_principalCongruenceFixedVectors_iff σ _).2 fun k hk => by rw [← h, hk, map_one, map_one, Module.End.one_apply], ?_⟩
  rw [← comp_alg, alg_apply, map_sum] at hne
  rw [actK, LinearMap.sum_apply]
  convert hne using 2 with x
  rw [LinearMap.smul_apply, map_smul, lift, ← h, red_invFun]
  rfl
end GlobalTheory.GLp.Supp
