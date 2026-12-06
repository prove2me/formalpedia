-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.levelAgree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:29:40.678859+00:00
-- url     : https://prove2.me/submissions/b33083ba-ae7e-4a00-be52-12c30afd46fc

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_31.hex_38.Thm_GlobalTheory_StepData_LatFrame_conj_apply
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_StepData_exists_diag_blocks
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_StepData_mem_parahoric
import Theorems.hex_58.hex_d0.Thm_GlobalTheory_StepData_parahoric_lam
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_SymBridge_ComplRes_intAt_of_v
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_v_eq_one_iff_red
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_SymBridge_Coords_xPos_lt
import Theorems.hex_ef.hex_41.Thm_GlobalTheory_TwBridge_Lev_dc_iff
import Theorems.hex_9c.hex_a5.Thm_GlobalTheory_TwBridge_Lev_det_block
import Theorems.hex_6d.hex_11.Thm_GlobalTheory_TwBridge_Lev_mem_par_iff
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
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (W : TwData k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → cst.Ok → AtTwist (R := R) sel mu cst σ₀ P ι s W → LevelAgree Ch sel mu cst σ₀ P ι s W := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s W _ _ ν _ _ hA j c h γ g hg
  have hc : c = cOf R j := by have := hA.steps; unfold cOf; omega
  subst hc
  obtain ⟨e, he, hg⟩ := hg
  obtain rfl : g = phi ι e γ := Units.ext hg
  have hn : R.N j = R.k + j * (R.t + 1) := rfl
  set o := stdOrd (Fin R.k) (Fin R.t) j (cOf R j) h with ho
  have hconj : ∀ g : GL _ k, (plainFrame (k := k) o).conj.symm g = (reGL o).symm g := fun g => by
    rw [MulEquiv.symm_apply_eq, LatFrame.conj_apply, show (plainFrame (k := k) o).bas = 1 from rfl,
      show (plainFrame (k := k) o).ord = o from rfl, MulEquiv.apply_symm_apply]
    simp
  have hJ : ∀ g, g ∈ ((W.T s R).lev j (cOf R j) h).J ↔ (reGL o).symm g ∈ (parahoric _ (Fin j × Fin R.t) W.δ W.tame).J :=
    fun g => by rw [← hconj]; rfl
  have hmem : ∀ γ : AutY X R j, phi ι e γ ∈ ((W.T s R).lev j (cOf R j) h).J ↔ γ ∈ Jat (Pr := Pr) cst.sharp j P.1 := fun γ => by
    rw [hJ, Jat, if_neg hA.nmem]
    exact mem_par_iff hA.compl W.unif h hn he W.tame γ
  refine ⟨hmem γ, fun hg' => ?_, fun _ γ' g' hg' => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_parahoric.1 ((hJ _).1 hg')
    obtain ⟨-, D, hD, eD⟩ := exists_diag_blocks h1 h2
    have e1 : ((W.T s R).lev j (cOf R j) h).lam ⟨_, hg'⟩ = W.δ (Matrix.GeneralLinearGroup.det D) :=
      parahoric_lam (δ := W.δ) (hδ := W.tame) ⟨(plainFrame (k := k) o).conj.symm (phi ι e γ), hg'⟩ D
        (eD.trans (by rw [← hconj]))
    have e2 := det_block (ι := ι) h hn he γ
    rw [← eD, ← Matrix.GeneralLinearGroup.val_det_apply] at e2
    have hv := valuation_det_of_mem_KO hD
    rw [e2] at hv
    have hi := GlobalTheory.SymBridge.ComplRes.intAt_of_v hA.compl hv.le
    rw [e1, hA.del _ _ hi ((GlobalTheory.SymBridge.ComplRes.v_eq_one_iff_red hA.compl W.unif hi).1 hv) e2, lamRow, if_neg hA.nmem,
      LocE.lamQB, map_inv₀]
  · obtain ⟨e', he', hg'⟩ := hg'
    obtain rfl : e' = e := Equiv.ext fun a => Fin.ext ((he' a).trans (he a).symm)
    obtain rfl : g' = phi ι e' γ' := Units.ext hg'
    exact dc_iff ι hA.compl.dense (fun a => GlobalTheory.SymBridge.Coords.xPos_lt a) he _
      (fun u hu => (hJ u).2 (((parahoric _ (Fin j × Fin R.t) W.δ W.tame).reindex o).KOne_le hu)) _ hmem γ γ'
