-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.bset_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:30.972759+00:00
-- url     : https://prove2.me/submissions/051189b8-4937-4782-a06e-c649ee1636a3

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_82.hex_2b.Thm_GlobalTheory_HatNF_Den_mD
import Theorems.hex_59.hex_a0.Thm_GlobalTheory_HatNF_Den_mDb
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_HatNF_Den_mDi
import Theorems.hex_d3.hex_54.Thm_GlobalTheory_HatNF_Den_mDbi
import Theorems.hex_8b.hex_1d.Thm_GlobalTheory_HatNF_Den_D_Di
import Theorems.hex_25.hex_a8.Thm_GlobalTheory_HatNF_Den_Db_Dbi
import Theorems.hex_fb.hex_71.Thm_GlobalTheory_HatNF_Den_star_inv
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_HatNF_Den_star_D
import Theorems.hex_4a.hex_5b.Thm_Formalism_FourierDecayAlt_P_Fr10_star_inv
import Theorems.hex_e4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr7_star_inv
import Theorems.hex_a5.hex_5d.Thm_Formalism_FourierDecayAlt_P_Fr8_star_inv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable {P : M.Par} (d : Q.NFData P A)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (H : HatHyp d) {b : A} (hb : b ∈ bset d) : star b ∈ bset d := by
  obtain ⟨-, hs, hR, -, hc, hci, -⟩ := H
  obtain ⟨hRs, -⟩ := hR
  have hs' : star d.L.ζ = d.L.ζb ∧ star d.L.nab = d.L.nabs ∧ star d.L.TT = d.L.TT := hs
  have hzb : star d.L.ζb = d.L.ζ := by rw [← hs'.1, star_star]
  have hD : star d.L.D = d.L.Db := star_D d.L hs hc
  have hDb : star d.L.Db = d.L.D := by rw [← hD, star_star]
  have hDi : star d.L.Di = d.L.Dbi := star_inv (D_Di d.L) (Db_Dbi d.L) hD
  have hDbi : star d.L.Dbi = d.L.Di := star_inv (Db_Dbi d.L) (D_Di d.L) hDb
  unfold bset at hb ⊢
  have m1 : ∀ x, x ∈ ({d.L.ζi, d.L.ζbi, d.L.D * d.L.Dbi, d.L.Db * d.L.Di} : Set A) →
      x ∈ ({d.L.ζi, d.L.ζbi, d.L.D * d.L.Dbi, d.L.Db * d.L.Di} ∪ Set.range d.κ ∪
        ssn d '' Set.Icc 1 (P.k - 1) ∪ (fun l => star (ssn d l)) '' Set.Icc 1 (P.k - 1)) :=
    fun x hx => Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hx))
  rcases hb with ((hb | ⟨g, rfl⟩) | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩
  · rcases hb with rfl | rfl | rfl | rfl
    · rw [star_inv d.L.ζ_ζi d.L.ζb_ζbi hs'.1]; exact m1 _ (by simp)
    · rw [star_inv d.L.ζb_ζbi d.L.ζ_ζi hzb]; exact m1 _ (by simp)
    · rw [star_mul, hDbi, hD, (fm_comm d.L (mDi d.L) (mDb d.L)).eq]; exact m1 _ (by simp)
    · rw [star_mul, hDi, hDb, (fm_comm d.L (mDbi d.L) (mD d.L)).eq]; exact m1 _ (by simp)
  · rw [hRs g]
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨_, rfl⟩))
  · exact Set.mem_union_right _ ⟨l, hl, rfl⟩
  · rw [star_star]
    exact Set.mem_union_left _ (Set.mem_union_right _ ⟨l, hl, rfl⟩)
end GlobalTheory.HatNF.Den
