-- Prove2me | solution 2 for Formalism.L2.Col.squarePk_dualP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:49:10.423647+00:00
-- url     : https://prove2.me/submissions/3642ee79-fa52-4be3-9290-6cc10865e479

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_1d.hex_e1.Thm_Formalism_L2_Col_rf_gramK_one
import Theorems.hex_38.hex_a0.Thm_Formalism_L2_Col_rf_hdualFr_tauLat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_21.hex_4e.Thm_Formalism_L2_Col_squarePk_del_le
import Theorems.hex_be.hex_13.Thm_Formalism_L2_DIV_nabDelDual
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_e4.hex_75.Thm_Formalism_L2_DIV_pairNondeg
import Theorems.hex_ad.hex_07.Thm_Formalism_L2_DIV_pairSymm
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hl : ∀ d, Submodule.IsLattice X.E (L d))
    (hu : ∀ d, IsUnimodular (hStd X.E n) (L d)) : (squarePk X lam L).DualP where
  symm := pairSymm X.K X.Tau n lam _ fun τ => by rw [rf_gramK_one, Matrix.conjTranspose_one]
  nondeg := pairNondeg X.K X.Tau n lam _ fun τ => by rw [rf_gramK_one, Matrix.det_one]; exact isUnit_one
  nab_lat d := (nabDelLattice X.K X.Tau n lam _ fun τ => tauLatLattice X.E X.K X.Tau n X.emb τ _ (hl d)).1
  del_le := squarePk_del_le X lam L
  dual d := by
    have h := (nabDelDual X.K X.Tau n lam (gramK X.emb 1) (fun τ => tauLat X.emb τ (L d))
      (fun τ => by rw [rf_gramK_one, Matrix.conjTranspose_one])
      (fun τ => by rw [rf_gramK_one, Matrix.det_one]; exact isUnit_one)
      (fun τ => tauLatLattice X.E X.K X.Tau n X.emb τ _ (hl d))).1
    show Formalism.HermitianLatticesTheory.dual (pairK lam (gramK X.emb 1)) (nabK lam fun τ => tauLat X.emb τ (L d)) =
      delK lam fun τ => tauLat X.emb τ (L d)
    rw [h]
    congr 1
    funext τ
    rw [rf_gramK_one, rf_hdualFr_tauLat hX (hl d) (hu d)]
end Formalism.L2.Col
