-- Prove2me | solution 1 for GlobalTheory.ConstLat.MinorQuot.exists_eq_colMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:48:20.933214+00:00
-- url     : https://prove2.me/submissions/638ee0e0-0792-4a82-ac3d-1663780d2792

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_70.hex_bb.Thm_GlobalTheory_ConstLat_MinorQuot_det_reindex
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)
namespace GlobalTheory.ConstLat.MinorQuot
theorem _root_.solution {k : ℕ} {S : Finset (Fin g)} (e : Fin k ≃ S) (h : 0 < colMinor w H S) :
    ∃ τ : Fin k → Fin n, w (H.submatrix τ (fun j => (e j).1)).det = colMinor w H S := by
  rcases isEmpty_or_nonempty (S → Fin n) with h0 | h0
  · unfold colMinor at h
    rw [Real.iSup_of_isEmpty] at h
    exact absurd h (lt_irrefl _)
  · obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : S → Fin n => w (H.submatrix σ Subtype.val).det)
    exact ⟨σ ∘ e, by rw [← det_reindex H e]; exact hσ⟩
end GlobalTheory.ConstLat.MinorQuot
