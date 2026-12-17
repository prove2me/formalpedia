-- Prove2me | solution 1 for GlobalTheory.SWInt.Model.exists_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:38.248236+00:00
-- url     : https://prove2.me/submissions/b49f3ff4-9912-49b5-aeb7-5ae594c73b4c

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
import Theorems.hex_54.hex_9b.Thm_GlobalTheory_SWInt_Model_exists_intM_eq_one
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_SWInt_Model_not_intConv_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_15.hex_31.Thm_GlobalTheory_SWInt_IsWeylElt_not_mem_siegelOf
import Theorems.hex_dd.hex_ab.Thm_GlobalTheory_SWInt_exists_complMet
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt GlobalTheory.SWInt.Model
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
namespace GlobalTheory.SWInt.Model
theorem _root_.solution : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (σ : E →ₐ[F] E) (J₂ : Matrix (Fin (2 + 2)) (Fin (2 + 2)) E) (T : GL (Fin (2 + 2)) E) (w : UA σ J₂)
    (νN : Measure (unipN σ J₂)), ComplMet σ 1 1 False ∧ IsWeylElt σ T w ∧ IsNormN σ νN ∧
    w ∉ siegelOf finSumFinEquiv (UG (cA σ) (incM F J₂)).subtype ∧
    (∃ f, IntConv νN w f 1 ∧ intM νN w f 1 = 1) ∧ ¬ IntConv νN w (fun _ => 1) 1 := by
  obtain ⟨F, E, _, _, _, _, _, σ, h⟩ := exists_complMet
  obtain ⟨hcm, -, ψ, -, l, JV, J, J₂, hl, -, -, hJ, h₂, T, hT, χ, -, -, K, -, -, ⟨w, hw⟩, ⟨ν, hν⟩, -⟩ := h 1 1
  exact ⟨F, E, _, _, _, _, _, σ, J₂, T, w, ν, h 1 1, hw, hν, hw.not_mem_siegelOf hT (by norm_num), exists_intM_eq_one hν w 1,
    not_intConv_one hcm hl hJ h₂ hT (by norm_num) hν w 1⟩
end GlobalTheory.SWInt.Model
