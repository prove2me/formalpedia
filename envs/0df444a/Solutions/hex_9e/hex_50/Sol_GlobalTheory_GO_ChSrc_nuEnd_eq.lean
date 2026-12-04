-- Prove2me | solution 1 for GlobalTheory.GO.ChSrc.nuEnd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:30:53.748041+00:00
-- url     : https://prove2.me/submissions/e164513b-c43c-43b0-89b5-8b5f659874f9

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_34.hex_29.Thm_GlobalTheory_GO_ChSrc_trueWt_eq
import Theorems.hex_4c.hex_a3.Thm_Formalism_L2_Col_Wts_nuW_eq_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
namespace GlobalTheory.GO.ChSrc
theorem _root_.solution {Pr : Primes X} (W : Wts X Pr.Word R) (u : Pr.Word) {i : ℕ} (hi : i < R.m) :
    nuEnd (W.hc u) i = Formalism.L2.Ker.nuLast W u i := by
  funext τ
  have h1 : ((sS (W.hc u) i τ : ℤ) : ℚ) = sExp' R ((W.hc u τ).e ⟨i, hi⟩) (i + 1) := (by
    rw [sS, dif_pos hi]; exact zOf_spec R _ ((W.hc u τ).e_int _) _)
  have h0 := W.nuW_eq_true u hi τ ⟨R.N i - 1, by have := R.N_pos i; omega⟩
  rw [← h1] at h0
  have h2 : (W.nuW u (i + 1) τ).detShift = (W.nuW u (i + 1) τ).w ⟨R.N i - 1, Nat.sub_lt (R.N_pos i) one_pos⟩ := dif_pos (R.N_pos i)
  rw [nuEnd, Formalism.L2.Ker.nuLast, h2, DomWeight.detShift, dif_pos (R.N_pos i), trueWt_eq]
  congr 1
  exact_mod_cast h0.symm
end GlobalTheory.GO.ChSrc
