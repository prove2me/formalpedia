-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.Imp.of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:34.610435+00:00
-- url     : https://prove2.me/submissions/ad9e2a54-4624-40f7-86f4-bd1c04571a6b

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_ThK_Dbl_Box_DP_add
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_ThK_Dbl_Box_DP_pure
import Theorems.hex_b1.hex_c1.Thm_GlobalTheory_ThK_Dbl_Box_DP_smul
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_ThK_Dbl_Box_DP_zero
import Theorems.hex_21.hex_ee.Thm_GlobalTheory_ThK_Dbl_Box_Imp_at
import Theorems.hex_4b.hex_b1.Thm_GlobalTheory_ThK_Dbl_Box_eval_adm
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_ThK_Dbl_Box_hasD
import Theorems.hex_6c.hex_f9.Thm_GlobalTheory_ThK_Dbl_Box_pt_self
import Theorems.hex_6e.hex_9e.Thm_GlobalTheory_ThK_Dbl_Box_schr_pt
import Theorems.hex_ad.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_hl_line_deriv
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_pt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {T : Module.End ℂ ((κ → AF F) → ℂ)} {g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)}
theorem solution (hψ : IsStd ψ) (h : Imp ψ T g) {w} (hw : At (evI F) w) (ha : nf w.1 ≠ 0) {Φ} (hΦ : Φ ∈ schA F κ) :
    T (D w Φ) = D (g w) (T Φ) := by
  induction hΦ using Submodule.span_induction with
  | mem Φ hm =>
    have hs : Φ ∈ schA F κ := Submodule.subset_span hm
    obtain ⟨f, φ, hφ, rfl⟩ := hm
    obtain ⟨G, hG, hD⟩ := hl_line_deriv (nf w.1) (linForm (nf w.2)) f
    funext z
    obtain ⟨S, hS⟩ := h.adm _ (eval_adm z) φ hφ
    have h1 := hD ha S
    have e : (fun t => S (G t)) = fun t : ℝ => schr ψ (realAd F t • g w) (T (pureA F f φ)) z := funext fun t => by
      rw [← hS, ← h.smul, ← h.impl _ _ hs]
      refine congrArg (fun Ψ => T Ψ z) (funext fun z' => ?_)
      rw [← pt_self z', schr_pt hψ hw, pureA_pt, hG]
      simp only [pureA_pt, hl, mul_assoc]
    rw [e, ← hS] at h1
    rw [D, DP_pure]
    exact h1.unique (hasD hψ (h.at hw) (h.pres _ hs) z)
  | zero => simp only [D, DP_zero, map_zero]
  | add _ _ h1 h2 i1 i2 => simp only [D] at *; rw [DP_add h1 h2, map_add, map_add, DP_add (h.pres _ h1) (h.pres _ h2), i1, i2]
  | smul c _ h1 i1 => simp only [D] at *; rw [DP_smul h1, map_smul, map_smul, DP_smul (h.pres _ h1), i1]
