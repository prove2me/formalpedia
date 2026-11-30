-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordProd.RowCell.jhMult_jac_ne_zero_of_jm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:50:45.580993+00:00
-- url     : https://prove2.me/submissions/e23323b0-1983-4673-8f95-194f545bbcb9

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding
import Theorems.hex_2b.hex_dc.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_isSubquotient_pullback
import Theorems.hex_a1.hex_8d.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_jac_dropPlacing_equiv
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_CompanionTheory_FineProd_TensorLine_piTensor_drop_equiv
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory.CompanionTheory.FineProd (dropHom)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.RowCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r r' N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.WordProd.RowCell
theorem _root_.solution (y : Fin r → IrrGL k) (o : Fin r' → Fin r) (ho : StrictMono o)
    (hz : ∀ j, (y j).1 ≠ 0 → j ∈ Set.range o) (hd : ∑ a, (y (o a)).1 = N)
    (f : (Σ j, Fin (y j).1) ≃ Fin N) (π : Representation ℂ (GL (Fin N) k) V)
    (h : jm (fun a => y (o a)) hd π ≠ 0) :
    jhMult (piTensor fun j => (y j).rep) (jac f π) ≠ 0 := by
  obtain ⟨φ⟩ := GlobalTheory.CompanionTheory.FineProd.TensorLine.piTensor_drop_equiv y o ho hz
  obtain ⟨ψ⟩ := jac_dropPlacing_equiv (fun j => (y j).1) o ho hz f π
  obtain ⟨χ⟩ := (Placing.parInd_jac_placing k _ _ _
    (stdBlocks (fun a => (y (o a)).1) hd) (dropPlacing (fun j => (y j).1) o ho hz f) V).2 π
  have h1 : IsSubquotient (piTensor fun a => (y (o a)).rep)
      (jac (dropPlacing (fun j => (y j).1) o ho hz f) π) :=
    (jhMult_ne_zero_iff.1 h).trans (.of_injective χ.toIntertwiningMap χ.toLinearEquiv.injective)
  have h2 := isSubquotient_pullback (dropHom (k := k) (fun j => (y j).1) o) h1
  exact jhMult_ne_zero_iff.2
    ((IsSubquotient.of_injective φ.toIntertwiningMap φ.toLinearEquiv.injective).trans
      (h2.trans (.of_injective ψ.symm.toIntertwiningMap ψ.symm.toLinearEquiv.injective)))
end GlobalTheory.CompanionTheory.WordProd.RowCell
