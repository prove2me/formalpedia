-- Prove2me | solution 1 for GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:22.312908+00:00
-- url     : https://prove2.me/submissions/d04b701a-8e01-41ae-8005-25a8be6fc687

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
import Theorems.hex_4b.hex_56.Thm_P2M_GlobalTheory_ThKLocSS_opStable_sup__5b8c799734d7
import Theorems.hex_99.hex_a0.Thm_P2M_GlobalTheory_ThKLocSS_opStable_inf__29ff377fc5fe
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ThKLocSS
theorem _root_.solution (V : Type) [AddCommGroup V] [Module ℂ V] (T : Set (Module.End ℂ V))
    (N D P : Submodule ℂ V) (hND : N ≤ D) (hN : OpStable T N) (hsoc : socleOver T N D = D) (hNP : N ≤ P)
    (hPD : P ≤ D) (hP : OpStable T P) :
    ∃ C : Submodule ℂ V, C ≤ D ∧ OpStable T C ∧ P ⊔ C = D ∧ P ⊓ C = N := by
  classical
  let s : Set (Submodule ℂ V) := {C | N ≤ C ∧ C ≤ D ∧ OpStable T C ∧ P ⊓ C = N}
  have hNs : N ∈ s := ⟨le_rfl, hND, hN, inf_eq_right.2 hNP⟩
  obtain ⟨C, -, hCmax⟩ := zorn_le_nonempty₀ s (fun c hcs hc y hy => by
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨le_trans (hcs hy).1 (le_sSup hy), sSup_le fun z hz => (hcs hz).2.1, ?_, ?_⟩,
      fun z hz => le_sSup hz⟩
    · intro t ht x hx
      obtain ⟨z, hz, hxz⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hx
      exact le_sSup hz ((hcs hz).2.2.1 t ht x hxz)
    · refine le_antisymm ?_ (le_inf hNP (le_trans (hcs hy).1 (le_sSup hy)))
      intro x hx
      obtain ⟨z, hz, hxz⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hx.2
      rw [← (hcs hz).2.2.2]
      exact ⟨hx.1, hxz⟩) N hNs
  obtain ⟨hNC, hCD, hC, hPC⟩ := hCmax.prop
  refine ⟨C, hCD, hC, ?_, hPC⟩
  by_contra hne
  have hPCD : P ⊔ C ≤ D := sup_le hPD hCD
  have hex : ∃ S, S ≤ D ∧ IsSimpleOver T N S ∧ ¬ S ≤ P ⊔ C := by
    by_contra hall
    push_neg at hall
    apply hne
    refine le_antisymm hPCD ?_
    rw [← hsoc]
    exact sup_le (le_trans hNP le_sup_left) (sSup_le fun S hS => hall S hS.1 hS.2)
  obtain ⟨S, hSD, hS, hSnot⟩ := hex
  have hNS : N ≤ S := hS.1.le
  have hPCst : OpStable T (P ⊔ C) := opStable_sup' hP hC
  have hmeet : S ⊓ (P ⊔ C) = N := by
    rcases hS.2.2 (S ⊓ (P ⊔ C)) (le_inf hNS (le_trans hNP le_sup_left)) inf_le_left
      (opStable_inf' hS.2.1 hPCst) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hSnot
  have hC's : C ⊔ S ∈ s := by
    refine ⟨le_trans hNC le_sup_left, sup_le hCD hSD, opStable_sup' hC hS.2.1, ?_⟩
    refine le_antisymm ?_ (le_inf hNP (le_trans hNC le_sup_left))
    have h1 : (C ⊔ S) ⊓ (P ⊔ C) = C := by
      rw [sup_inf_assoc_of_le S (le_sup_right : C ≤ P ⊔ C), hmeet, sup_eq_left.2 hNC]
    calc P ⊓ (C ⊔ S) ≤ P ⊓ ((C ⊔ S) ⊓ (P ⊔ C)) :=
          le_inf inf_le_left (le_inf inf_le_right (le_trans inf_le_left le_sup_left))
      _ = P ⊓ C := by rw [h1]
      _ = N := hPC
  have hle : C ⊔ S ≤ C := hCmax.2 hC's le_sup_left
  exact hSnot (le_trans (le_trans le_sup_right hle) le_sup_right)
end GlobalTheory.ThKLocSS
