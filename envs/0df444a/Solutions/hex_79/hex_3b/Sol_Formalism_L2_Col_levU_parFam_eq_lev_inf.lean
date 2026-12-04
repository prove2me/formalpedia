-- Prove2me | solution 1 for Formalism.L2.Col.levU_parFam_eq_lev_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:41:57.032583+00:00
-- url     : https://prove2.me/submissions/96c4c2ba-2a1a-4c08-9822-64e5fb3bf8cf

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Theorems.hex_3a.hex_61.Thm_Formalism_L2_Col_levU_eq_inf
import Theorems.hex_5d.hex_d4.Thm_Formalism_L2_Col_levU_parFam_eq_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable (hc : Formalism.BasicNotions.CMData F E) {n r : ℕ} [NeZero n] (h : r ≤ n) {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t)
  {SG : Finset (Pl E)} (P : LevFam E K r SG) (χ : ∀ w : SG, ℕ → (𝓞 E ⧸ w.1.asIdeal)ˣ →* Kˣ)
include ht hn
namespace Formalism.L2.Col
theorem _root_.solution (ST : Finset (Pl E)) :
    levU hc n ST SG (parFam h t s P χ).grp =
      Formalism.L2.DIV.lev hc (1 : Matrix (Fin n) (Fin n) E) (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (parDat h t s P χ) ⊓
        ⨅ Q ∈ ST, mirAt (F := F) n Q := by
  rw [levU_eq_inf, levU_parFam_eq_lev hc h ht hn P χ]
end Formalism.L2.Col
