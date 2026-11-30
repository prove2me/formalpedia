-- Prove2me | solution 1 for GlobalTheory.SymChain.SymData.exists_N_mul_embX_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:53:03.141173+00:00
-- url     : https://prove2.me/submissions/62c72425-1b14-49f0-87ae-dbe99cb585c7

import Mathlib
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecomposition
import Theorems.hex_71.hex_7d.Thm_GlobalTheory_SymDec_mem_KO_of_intM_det
import Theorems.hex_70.hex_58.Thm_GlobalTheory_SymDec_conj_inN
import Theorems.hex_a1.hex_42.Thm_GlobalTheory_SymDec_conj_embX
import Theorems.hex_f5.hex_f0.Thm_GlobalTheory_RootEx_Radical_embX_val
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_RootEx_Radical_mem_N_iff
import Theorems.hex_0b.hex_15.Thm_GlobalTheory_StepData_intM_fromBlocks
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_StepData_intM_one
import Theorems.hex_99.hex_d1.Thm_GlobalTheory_StepData_intM_zero
import Theorems.hex_3b.hex_ae.Thm_GlobalTheory_SymChain_SymData_mem_J_iff_pattern
import Theorems.hex_94.hex_6e.Thm_GlobalTheory_SymPattern_exists_of_pat
import Theorems.hex_1b.hex_b8.Thm_GlobalTheory_SymPattern_mul_fromBlocks_inl
import Theorems.hex_2d.hex_38.Thm_GlobalTheory_SymPattern_pat_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
namespace GlobalTheory.SymChain.SymData
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (s κ : ℕ) (S : GlobalTheory.SymChain.SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
    (hc : 0 + (s + 1) = s + 1) (x : S.P.J), ∃ (a b : S.P.J) (γ : GL (GlobalTheory.StepData.XIx (Fin κ) t 0) k),
    (GlobalTheory.StepData.typeFrame S.ϖ (GlobalTheory.StepData.stdOrd (Fin κ) t 0 (s + 1) hc)).conj
      (GlobalTheory.StepData.reGL (GlobalTheory.StepData.ixZero (Fin κ ⊕ Fin (s + 1)) t) (a : GL (Fin κ ⊕ Fin (s + 1)) k)) ∈
        GlobalTheory.RootEx.N k (GlobalTheory.StepData.XIx (Fin κ) t 0) (s + 1) (S.ρ + 1) ∧
    (GlobalTheory.StepData.typeFrame S.ϖ (GlobalTheory.StepData.stdOrd (Fin κ) t 0 (s + 1) hc)).conj
      (GlobalTheory.StepData.reGL (GlobalTheory.StepData.ixZero (Fin κ ⊕ Fin (s + 1)) t) (b : GL (Fin κ ⊕ Fin (s + 1)) k)) =
        GlobalTheory.RootEx.embX (s + 1) γ ∧
    GlobalTheory.StepData.MaxM (((a * b : S.P.J) : GL (Fin κ ⊕ Fin (s + 1)) k).val - (x : GL (Fin κ ⊕ Fin (s + 1)) k).val) := by
  classical
  intro k _ _ _ _ s κ S t _ _ hc x
  have hx := (SymData.mem_J_iff_pattern k s κ S x).1 x.2
  let M : Matrix (Fin κ ⊕ Fin (s + 1)) (Fin κ ⊕ Fin (s + 1)) k := fun a b =>
    if FreeTop S.ρ a b then (x : GL _ k).val a b else (1 : Matrix _ _ k) a b
  have hM : MaxM (M - (x : GL _ k).val) := by
    intro a b
    rw [Matrix.sub_apply]
    simp only [M]
    split_ifs with h
    · simp
    · rw [← neg_sub, Valuation.map_neg]; exact hx.2 a b h
  obtain ⟨x', hx'J, hx'M⟩ := S.P.exists_of_congr x.2 hM
  obtain ⟨u, hu, γ₀, hγ₀, e⟩ := GlobalTheory.SymPattern.exists_of_pat S.ρ x' (fun a b hab => by
    rw [hx'M]; simp [M, hab])
  have hγv : ∀ i j, γ₀.val i j = x'.val (Sum.inl i) (Sum.inl j) := by
    intro i j
    rw [e, Units.val_mul, Radical.embX_val, GlobalTheory.SymPattern.mul_fromBlocks_inl]
    have e1 : ∀ t, u.val (Sum.inl i) (Sum.inl t) = (1 : Matrix (Fin κ) (Fin κ) k) i t := by
      intro t; rw [hu _ _ (by simp [lev])]; simp [Matrix.one_apply]
    simp only [e1]; rw [← Matrix.mul_apply, Matrix.one_mul]
  have hxInt := intM_of_mem_KO hx.1
  have hγInt : IntM γ₀.val := by
    intro i j; rw [hγv, hx'M]; simp only [M]; split_ifs
    · exact hxInt _ _
    · exact intM_one _ _
  have hdet : γ₀.val.det = 1 := Radical.Uni.det (b := Fin.val) hγ₀
  have hbKO : embX (s + 1) γ₀ ∈ KO k (Fin κ ⊕ Fin (s + 1)) := by
    refine GlobalTheory.SymDec.mem_KO_of_intM_det ?_ ?_
    · rw [Radical.embX_val]
      exact intM_fromBlocks.2 ⟨hγInt, intM_zero, intM_zero, intM_one⟩
    · rw [Radical.embX_val, det_fromBlocks_zero₂₁, det_one, mul_one, hdet]
  have hbJ : embX (s + 1) γ₀ ∈ S.P.J := by
    refine (SymData.mem_J_iff_pattern k s κ S _).2 ⟨hbKO, fun a b hab => ?_⟩
    have h1 : InN (S.ρ + 1) (1 : GL (Fin κ ⊕ Fin (s + 1)) k) := fun r s _ => rfl
    have := GlobalTheory.SymPattern.pat_of_mul S.ρ 1 h1 γ₀ hγ₀ a b hab
    rw [one_mul] at this
    rw [this, sub_self, map_zero]; exact zero_lt_one
  have hue : u = x' * (embX (s + 1) γ₀)⁻¹ := by rw [e]; group
  have huJ : u ∈ S.P.J := by rw [hue]; exact S.P.J.mul_mem hx'J (S.P.J.inv_mem hbJ)
  refine ⟨⟨u, huJ⟩, ⟨embX (s + 1) γ₀, hbJ⟩, reGL (GlobalTheory.SymDec.epsZ t) γ₀, ?_, ?_, ?_⟩
  · exact (Radical.mem_N_iff _).2 (GlobalTheory.SymDec.conj_inN t S.ϖ hc (S.ρ + 1) hu)
  · exact GlobalTheory.SymDec.conj_embX t S.ϖ hc γ₀
  · change MaxM ((u * embX (s + 1) γ₀).val - (x : GL _ k).val)
    rw [← e, hx'M]; exact hM
end GlobalTheory.SymChain.SymData
