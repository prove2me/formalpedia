-- Prove2me | solution 1 for GlobalTheory.LvT.WtSign.signLaw_of_inAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:57.176267+00:00
-- url     : https://prove2.me/submissions/875c94b3-dc28-4fc9-b327-18333403c20e

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_56.hex_16.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_uLast_nonpos
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_Mem_Num_Chosen_iota_inv
import Theorems.hex_20.hex_7e.Thm_GlobalTheory_Mem_Num_Chosen_top_ex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
open GlobalTheory.Mem.Num
theorem solution (C : Formalism.MainNotions.Inhab.FC) (s : Scale) {R : Ranks} (H : Host R) (a b : R.A → ℤ) (δ : ℕ → Bool)
    (hb : ∀ t ∈ H.TT, 0 ≤ b t) {ι : Type} (g : ι → R.GG) (hc : ι → HCParam R)
    (h : ∀ τ, ∃ h : (inAt C s H a b δ (g τ)).OK R, hc τ = (inAt C s H a b δ (g τ)).hc R h) :
    SignLaw hc fun τ => g τ ∈ H.topPlaces := by
  have hk := R.m_add_three_le_k
  have hu : ∀ τ, uLast (hc τ) = ((inAt C s H a b δ (g τ)).Uk : ℚ) + 1 / 2 := fun τ => by
    obtain ⟨h1, h2⟩ := h τ
    rw [h2]
    show (((inAt C s H a b δ (g τ)).uZ R (R.k - 1) : ℤ) : ℚ) + 1 / 2 = _
    unfold HCIn.uZ
    rw [if_neg (by omega), if_pos (by omega)]
  refine ⟨fun τ hτ => ?_, fun τ => eFirst_ge_of_uLast_nonpos _ ?_⟩
  · obtain ⟨t, ht, e⟩ := Chosen.top_ex H hτ
    have h1 : (0 : ℚ) ≤ (b t : ℚ) := by exact_mod_cast hb t ht
    obtain ⟨c, hc2⟩ := R.k_even
    have h2 : R.k / 2 = c := by omega
    have h3 : (R.k : ℚ) = c + c := by exact_mod_cast hc2
    have h4 : (inAt C s H a b δ (g τ)).Uk = -b t - (c : ℤ) := by
      simp only [inAt, if_pos hτ, h2]
      rw [e, Chosen.iota_inv]
    rw [hu, h4, h3]
    push_cast
    linarith
  · have h1 : ((inAt C s H a b δ (g τ)).Uk : ℚ) ≤ -1 := by exact_mod_cast (h τ).1.2.2.2.1
    rw [hu]
    linarith
