-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_of_jhMult_eq_one_32000b50d3aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:01.967527+00:00
-- url     : https://prove2.me/submissions/e3f38be1-63e0-44da-b4a9-a849a4166d77

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_53.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_two_le_jhMult_590d926d25ff
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TD
theorem _root_.solution {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    {B : Representation ℂ (GL (Fin N) k) V} (hB : IsSmooth B)
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} (hτ : τ.IsIrreducible)
    (h1 : jhMult τ (jac e B) = 1)
    (occ : ∀ {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (GL (Fin N) k) U),
      Nontrivial U → IsSubquotient ρ B → IsSubquotient τ (jac e ρ)) : B.IsIrreducible := by
  have hsub : IsSubquotient τ (jac e B) := jhMult_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have hnt : Nontrivial V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    obtain ⟨S, f, hf⟩ := hsub
    haveI := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible hτ
    haveI : Subsingleton (Jacquet B (unipRad k e)) := (Submodule.mkQ_surjective _).subsingleton
    haveI : Subsingleton S.toSubmodule := inferInstance
    exact not_subsingleton _ (Function.Surjective.subsingleton hf)
  show IsSimpleOrder (Subrepresentation B)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have : x ∈ (⊤ : Subrepresentation B).toSubmodule := trivial
    rw [← h] at this
    exact hx this
  by_contra hS
  push_neg at hS
  obtain ⟨hS0, hS1⟩ := hS
  have n1 : Nontrivial S.toSubmodule := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hS0 (le_antisymm (fun v hv => ?_) bot_le)
    have : (⟨v, hv⟩ : S.toSubmodule) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have n2 : Nontrivial ((⊤ : Subrepresentation B).toSubmodule ⧸
      S.toSubmodule.comap (⊤ : Subrepresentation B).toSubmodule.subtype) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hS1 (le_antisymm le_top fun v _ => ?_)
    have h0 : (Submodule.Quotient.mk (⟨v, trivial⟩ : (⊤ : Subrepresentation B).toSubmodule) :
      _ ⧸ S.toSubmodule.comap (⊤ : Subrepresentation B).toSubmodule.subtype) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero (S.toSubmodule.comap (⊤ : Subrepresentation B).toSubmodule.subtype)).1 h0
  let ι : S.toRepresentation.IntertwiningMap B := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let q : B.IntertwiningMap (subQuot ⊤ S) :=
    ⟨Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (⊤ : Subrepresentation B).toSubmodule LinearMap.id
      (fun _ => trivial), fun _ => rfl⟩
  have hq : Function.Surjective q := fun x => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨v.1, rfl⟩
  have h2 := two_le_jhMult e hB S hτ (occ _ n1 (.of_injective ι Subtype.val_injective))
    (occ _ n2 (.of_surjective q hq))
  rw [h1] at h2
  exact absurd h2 (by norm_num)
end GlobalTheory.CompanionTheory.Hypotheses₂.TD
