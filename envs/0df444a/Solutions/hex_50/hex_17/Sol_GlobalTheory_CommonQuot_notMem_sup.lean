-- Prove2me | solution 1 for GlobalTheory.CommonQuot.notMem_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:43.407177+00:00
-- url     : https://prove2.me/submissions/90c4806d-fb38-4dad-b9cc-54df99c2b763

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_29.hex_6d.Thm_GlobalTheory_CommonQuot_hw_sup
import Theorems.hex_4e.hex_f0.Thm_GlobalTheory_CommonQuot_zero_of_line
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution {X : GKMod p q} {x0 : X.V} {Λ : Ix p q → ℚ} (hx0 : IsHW X.act Λ x0)
    (hone : ∀ w ∈ hwSub X.act Λ, ∃ c : ℂ, w = c • x0) {A B : Submodule ℂ X.V}
    (hA : ∀ Z, ∀ y ∈ A, X.act Z y ∈ A) (hB : ∀ Z, ∀ y ∈ B, X.act Z y ∈ B)
    (hxA : x0 ∉ A) (hxB : x0 ∉ B) : x0 ∉ A ⊔ B := by
  intro hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨W, hW, hzW, hWs⟩ := X.kfin z
  haveI := hW
  haveI : FiniteDimensional ℂ ↥(W ⊓ B) := Submodule.finiteDimensional_of_le inf_le_left
  have sB : KStable X.act B := fun Z _ w hw => hB Z w hw
  have sA : KStable X.act A := fun Z _ w hw => hA Z w hw
  have hm : x0 ∈ A ⊔ (W ⊓ B) := by rw [← hyz]; exact Submodule.add_mem_sup hy ⟨hzW, hz⟩
  obtain ⟨y', hy', z', hz', h1, h2, h3⟩ := hw_sup (a := X.act) (fun Y Z _ _ => X.lie Y Z) X.wts sA
    (GlobalTheory.BlockReps.stable_inf hWs sB) hm hx0.2
  have e1 := zero_of_line hone hxA h1 hy'
  have e2 := zero_of_line hone hxB h2 hz'.2
  apply hx0.1
  rw [← h3, e1, e2, add_zero]
end GlobalTheory.CommonQuot
