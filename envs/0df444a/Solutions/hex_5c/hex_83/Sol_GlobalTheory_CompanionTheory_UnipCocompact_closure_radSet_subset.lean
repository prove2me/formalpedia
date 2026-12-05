-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnipCocompact.closure_radSet_subset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:02.134009+00:00
-- url     : https://prove2.me/submissions/e30926c9-7bfa-4a2a-92f6-4f5b4d2edcc5

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one
import Theorems.hex_20.hex_85.Thm_GlobalTheory_UnipFlagCore_adj_adj
import Theorems.hex_e0.hex_a7.Thm_GlobalTheory_UnipFlagCore_adj_mat
import Theorems.hex_3f.hex_6c.Thm_GlobalTheory_UnipFlagCore_adj_mul
import Theorems.hex_ab.hex_92.Thm_GlobalTheory_UnipFlagCore_exists_dual
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_UnipFlagCore_fam_st
import Theorems.hex_de.hex_28.Thm_GlobalTheory_UnipFlagCore_idem_complete
import Theorems.hex_52.hex_ce.Thm_GlobalTheory_UnipFlagCore_mem_radSet_iff
import Theorems.hex_d3.hex_66.Thm_GlobalTheory_UnipFlagCore_raise_le
import Theorems.hex_5c.hex_3a.Thm_GlobalTheory_UnipFlagCore_raise_mul
import Theorems.hex_17.hex_81.Thm_GlobalTheory_UnipFlagCore_raise_st
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipCocompact
open GlobalTheory.UnipFlagCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
theorem solution (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) {X : Matrix (Fin n) (Fin r) E}
    (hC : LinearIndependent E Xᵀ) (h0 : cT (σ : E →+* E) X * J * X = 0) {g : HA (AF F) σ J}
    (hg : g ∈ Subgroup.closure (radSet σ J X Fin.val)) : g ∈ radSet σ J X Fin.val := by
  obtain ⟨L, hL, hLL⟩ := exists_dual hσ hJ X hC h0
  have hd : ∀ j : Fin r, (j : ℕ) < r := fun j => j.2
  have he := idem_complete hσ hJ X L hL h0 hLL
  have hs := fam_st (adj_mul hσ hJ) (adj_adj hσ hJ) (idem (F := F) X L) (Fin.val : Fin r → ℕ) r
  have h1 := GlobalTheory.TwoStepUnipotent.st_one (adj_mul hσ hJ) (adj_adj hσ hJ)
  rw [mem_radSet_iff hσ hJ X L hL h0 hLL hd]
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact (mem_radSet_iff hσ hJ X L hL h0 hLL hd x).1 hx
  | one => exact (sub_self (1 : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))).symm ▸ zero_mem _
  | mul x y _ _ hx hy =>
    have e : (HA.mat _ σ J (x * y)).1 = (HA.mat _ σ J x).1 * (HA.mat _ σ J y).1 := rfl
    rw [e]
    generalize (HA.mat _ σ J x).1 = a at hx ⊢
    generalize (HA.mat _ σ J y).1 = b at hy ⊢
    have : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
    rw [this]
    exact add_mem (add_mem (raise_le 0 (raise_mul he 0 hx hy)) hx) hy
  | inv x _ hx =>
    have := raise_st (adj_mul hσ hJ) (adj_adj hσ hJ) hs 0 hx
    rwa [map_sub, adj_mat hσ hJ, h1] at this
