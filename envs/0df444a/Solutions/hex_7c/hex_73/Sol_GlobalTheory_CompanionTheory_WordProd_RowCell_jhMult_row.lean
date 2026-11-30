-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordProd.RowCell.jhMult_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:15.38728+00:00
-- url     : https://prove2.me/submissions/873463cd-0b92-4d54-bc7b-1a89c80d59b6

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding
import Theorems.hex_9e.hex_2d.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_jhMult_jac_ne_zero_of_jm
import Theorems.hex_fb.hex_85.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_sigma_clOf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
namespace GlobalTheory.CompanionTheory.WordProd.RowCell
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n p N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (zz : Fin n → IrrGL k) (σ : Fin p ↪o Fin n) (c : Fin n → ℕ), (∀ a, c (σ a) = (zz (σ a)).1) → (∀ j, j ∉ Set.range σ → c j = 0) → ∀ (hz : ∑ a, (zz (σ a)).1 = N) (f : (Σ j, Fin (c j)) ≃ Fin N), jm (fun a => zz (σ a)) hz π ≠ 0 → jhMult (piTensor fun j => (clOf (zz j) (c j)).rep.ρ) (jac f π) ≠ 0 := by
  intro k _ _ _ _ n p N V _ _ π _ zz σ c hc h0 hz f h
  let y : Fin n → IrrGL k := fun j => ⟨c j, clOf (zz j) (c j)⟩
  have hy : (fun a => y (σ a)) = fun a => zz (σ a) := funext fun a => sigma_clOf _ _ (hc a)
  have key : ∀ (x x' : Fin p → IrrGL k) (_ : x = x') (hx : ∑ a, (x a).1 = N) (hx' : ∑ a, (x' a).1 = N),
      jm x hx π = jm x' hx' π := by
    rintro x _ rfl _ _
    rfl
  have hd : ∑ a, (y (σ a)).1 = N := by
    rw [← hz]
    exact Finset.sum_congr rfl fun a _ => hc a
  exact jhMult_jac_ne_zero_of_jm y σ σ.strictMono
    (fun j hj => by_contra fun hn => hj (h0 j hn)) hd f π (by rwa [key _ _ hy hd hz])
end GlobalTheory.CompanionTheory.WordProd.RowCell
