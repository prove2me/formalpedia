-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.bset_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:11.045146+00:00
-- url     : https://prove2.me/submissions/bb0fc4a3-808f-4b57-981b-b5be2f631b02

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_82.hex_2b.Thm_GlobalTheory_HatNF_Den_mD
import Theorems.hex_59.hex_a0.Thm_GlobalTheory_HatNF_Den_mDb
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_HatNF_Den_mDi
import Theorems.hex_d3.hex_54.Thm_GlobalTheory_HatNF_Den_mDbi
import Theorems.hex_b8.hex_17.Thm_GlobalTheory_HatNF_Den_star_fns
import Theorems.hex_d6.hex_be.Thm_GlobalTheory_HatNF_Den_ssn_comm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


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
theorem _root_.solution [StarModule ℂ A] (H : HatHyp d) {b : A} (hb : b ∈ bset d) {f : A} (hf : f ∈ d.L.fns) :
    Commute b f := by
  obtain ⟨-, hs, hR, -, hc, hci, -⟩ := H
  have hR' := hR
  obtain ⟨-, hRk, -⟩ := hR'
  have hff : f ∈ fm d.L := of_fns d.L hf
  unfold bset at hb
  rcases hb with ((hb | ⟨g, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩
  · rcases hb with rfl | rfl | rfl | rfl
    · exact fm_comm d.L (of_fns d.L (m_ζi d.L)) hff
    · exact fm_comm d.L (of_fns d.L (m_ζbi d.L)) hff
    · exact fm_comm d.L (mul_mem (mD d.L) (mDbi d.L)) hff
    · exact fm_comm d.L (mul_mem (mDb d.L) (mDi d.L)) hff
  · exact hRk g f (Set.mem_union_left _ hf)
  · exact ssn_comm d hR l hf
  · have h1 := (ssn_comm d hR l (star_fns d.L hs hc hci hf)).star_star
    rwa [star_star] at h1
end GlobalTheory.HatNF.Den
