-- Prove2me | solution 1 for GlobalTheory.TwBridge.PhiProof.phi_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:30.39962+00:00
-- url     : https://prove2.me/submissions/ea4df74b-e466-453a-86ef-c5e8c5395416

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_SymBridge_EntryBases_atN_val
import Theorems.hex_85.hex_b0.Thm_GlobalTheory_SymBridge_EntryBases_eN_val
import Theorems.hex_32.hex_8b.Thm_GlobalTheory_SymBridge_EntryBases_stdOrd_place
import Theorems.hex_1b.hex_63.Thm_GlobalTheory_TwBridge_PhiProof_core
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_TwBridge_PhiProof_fIdx_zero
import Theorems.hex_e3.hex_8c.Thm_GlobalTheory_TwBridge_PhiProof_refl_coords
import Theorems.hex_3d.hex_0e.Thm_GlobalTheory_TwBridge_PhiProof_scE_zero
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu)
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k)
  (s : ℕ) (W : TwData k)
theorem solution (hA : AtTwist (R := R) sel mu cst σ₀ P ι s W)
    (e' : XIx (Fin R.k) (Fin R.t) (s + 1) ⊕ Fin 0 ≃ Fin (R.N (s + 1) + cOf R (s + 1)))
    (e : Ix (Fin R.k ⊕ Fin (s + 1)) (Fin R.t) (s + 2) ≃ Fin (R.N R.m - 1 + 0)) (he' : IsOrdY e') (he : IsOrd zPos e)
    (x : HomE X.E (R.N (s + 1) + cOf R (s + 1)) (R.N R.m - 1 + 0)) :
    (W.T s R).PhiTop (toLoc ι e e' x) = σ₀ (PhiTop Ch mu cst.sharp s P.1 x) := by
  have hm := hA.steps
  have hPhi : PhiTop Ch mu cst.sharp s P.1 x = LocE.PhiQ (qOf P.1) (resChar (mu : Chr X.F X.E X.K) P.1) R.k R.r
      (cOf R (s + 1)) (R.N (s + 1)) 0 (R.N R.m - 1) x := by
    unfold PhiTop; rw [if_neg hA.nmem]
  have hT : (W.T s R).PhiTop (toLoc ι e e' x) = parPhi W.δ
      ((LatFrame.refl k (Ix (Fin R.k ⊕ Fin (s + 1)) (Fin R.t) (s + 2))).coords
        (plainFrame (stdOrd (Fin R.k) (Fin R.t) (l := s + 1) (s + 1) 0 rfl)) (toLoc ι e e' x)) := rfl
  have hc2 : 0 = cOf R (s + 1) := by simp only [cOf]; omega
  have hY : ∀ a b, (LatFrame.refl k (Ix (Fin R.k ⊕ Fin (s + 1)) (Fin R.t) (s + 2))).coords
      (plainFrame (stdOrd (Fin R.k) (Fin R.t) (l := s + 1) (s + 1) 0 rfl)) (toLoc ι e e' x) a b =
      ι (LocE.entB (qOf P.1) R.k (cOf R (s + 1)) (R.N (s + 1)) 0 (R.N R.m - 1) 0 0 x (zPos a) (zPos b)) := by
    intro a b
    have ha1 : (e a).val = LocE.fIdx R.k 0 (R.N R.m - 1) (zPos a) := by rw [fIdx_zero]; exact he a
    have hb1 : (e' (stdOrd (Fin R.k) (Fin R.t) (l := s + 1) (s + 1) 0 rfl b)).val =
        LocE.fIdx R.k (cOf R (s + 1)) (R.N (s + 1)) (zPos b) :=
      (EntryBases.stdOrd_place (κ := R.k) (τ := R.t) (j := s + 1) (c := 0) (l := s + 1) rfl rfl e' he' b).1.trans (by rw [← hc2]; rfl)
    rw [refl_coords]
    simp only [toLoc, LocE.entB, scE_zero, sub_self, zpow_zero, mul_one]
    rw [← ha1, ← hb1, EntryBases.eN_val, EntryBases.atN_val]
  have hr : R.r = R.k + (s + 1) := by simp only [Ranks.r]; omega
  have hb : R.N R.m - 1 + 0 = R.k + (s + 1) + (s + 2) * R.t := by
    simp only [Ranks.N, hm, add_mul, mul_add, one_mul, mul_one]; omega
  have ha : R.N (s + 1) + cOf R (s + 1) = R.k + (s + 1) + (s + 1) * R.t := by
    simp only [Ranks.N, cOf, mul_add, mul_one]; omega
  have hcore := core P.1 (qOf P.1) ι W.ϖ σ₀ (resChar (mu : Chr X.F X.E X.K) P.1) W.δ hA.compl W.unif hA.del hr hb ha
    (fun p p' => LocE.entB (qOf P.1) R.k (cOf R (s + 1)) (R.N (s + 1)) 0 (R.N R.m - 1) 0 0 x p p') _ hY
  rw [hT, hPhi]
  unfold LocE.PhiQ
  split_ifs with hc
  · exact hcore.1 hc
  · rw [map_zero]; exact hcore.2 hc
