-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.det_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:41.554833+00:00
-- url     : https://prove2.me/submissions/da3e6cc6-bd0f-4fd9-b4da-c76c643e087c

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_fd.hex_ac.Thm_GlobalTheory_TwBridge_Lev_eN_eq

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
theorem solution (h : j + c = s + 1) (hn : n = κ + j * (τ + 1))
    {e : XIx (Fin κ) (Fin τ) j ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos xPos n) e) (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    ((reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ)).val.toBlocks₂₂.det =
      ι (Matrix.det (Matrix.of fun a b : Fin (n - (κ + j)) =>
        Loc.atN (γ.toLinearMap (Loc.eN E (n + c) (κ + j + b.1))) (κ + j + a.1))) := by
  have hm : j * τ = n - (κ + j) := by
    have : j * (τ + 1) = j * τ + j := by ring
    omega
  let f : Fin j × Fin τ ≃ Fin (n - (κ + j)) := finProdFinEquiv.trans (finCongr hm)
  have hf : ∀ p, κ + j + (f p).1 = (e (.inl (.inr p))).1 := fun p => by
    rw [he]
    simp [f, yPos, xPos, finProdFinEquiv]
    ring
  rw [RingHom.map_det, ← det_submatrix_equiv_self f]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, submatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [hf, hf, eN_eq, Loc.atN, dif_pos (Fin.is_lt _)]
  rfl
