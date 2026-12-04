-- Prove2me | solution 1 for GlobalTheory.PstFaithful.exists_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:07.435702+00:00
-- url     : https://prove2.me/submissions/61a5b761-d8fa-4f7c-b505-781472ce266e

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful
variable {l : ℕ} [hl : Fact l.Prime] (LL : FinExt l)
namespace GlobalTheory.PstFaithful
theorem _root_.solution {k L U D : Type} [Field k] [Field L] [Field U] [Algebra k L] [Algebra k U]
    [AddCommGroup D] [Module L D] (m : U →+* End L D)
    (hm : ∀ c : k, m (algebraMap k U c) = algebraMap L _ (algebraMap k L c)) :
    ∃ α : U ⊗[k] L →+* End L D, ∀ c a, α (c ⊗ₜ a) = m c * algebraMap L _ a := by
  let : Module k D := Module.compHom D (algebraMap k L)
  have : IsScalarTower k L D := .of_algebraMap_smul fun _ _ => rfl
  let mU : U →ₐ[k] End L D := { m with commutes' := hm }
  exact ⟨(Algebra.TensorProduct.lift mU (IsScalarTower.toAlgHom k L (End L D))
    fun c a => (Algebra.commutes a (m c)).symm).toRingHom, fun _ _ => rfl⟩
end GlobalTheory.PstFaithful
