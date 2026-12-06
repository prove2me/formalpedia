-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.par_iff_mat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:38:50.151289+00:00
-- url     : https://prove2.me/submissions/12ce95ed-4d3a-4447-949b-619e890a849e

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_SymBridge_ComplRes_v_div_q
import Theorems.hex_8b.hex_b5.Thm_GlobalTheory_TwBridge_Lev_pos_stdOrd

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
variable {E k : Type} [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} {κ τ j c s n : ℕ}
theorem solution (hc : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (h : j + c = s + 1) (hn : n = κ + j * (τ + 1))
    {e : XIx (Fin κ) (Fin τ) j ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos xPos n) e) (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    Par P q (κ + j) n c γ ↔ IntM ((reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ)).val ∧
      MaxM ((reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ)).val.toBlocks₂₁ := by
  set o := stdOrd (Fin κ) (Fin τ) j c h
  have hv : ∀ x y, ((reGL o).symm (phi ι e γ)).val x y = ι (γ (Pi.single (e (o y)) 1) (e (o x))) := fun _ _ => rfl
  refine and_congr ⟨fun H x y => (hc.int _).2 (H _ _), fun H l l' => ?_⟩ ⟨fun H x y => ?_, fun H l l' h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := (o.trans e).surjective l
    obtain ⟨y, rfl⟩ := (o.trans e).surjective l'
    exact (hc.int _).1 (H x y)
  · refine (GlobalTheory.SymBridge.ComplRes.v_div_q hc hu _).2 (H (e (o (.inr x))) (e (o (.inl y))) ?_ ?_)
    · rw [he, pos_stdOrd h hn]; rfl
    · rw [he, pos_stdOrd h hn]; simp
  · obtain ⟨x, rfl⟩ := (o.trans e).surjective l
    obtain ⟨y, rfl⟩ := (o.trans e).surjective l'
    rw [Equiv.trans_apply, he, pos_stdOrd h hn] at h1 h2
    rcases x with x | x
    · simp at h1
    rcases y with y | y
    · exact (GlobalTheory.SymBridge.ComplRes.v_div_q hc hu _).1 (H x y)
    · simp at h2
