-- Prove2me | solution 1 for Formalism.L2.Col.mem_MtildeV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:14.986001+00:00
-- url     : https://prove2.me/submissions/989e956a-1820-4859-9c71-1ad69eb56ee0

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_29.hex_12.Thm_Formalism_L2_Col_mem_EqFun_split
import Theorems.hex_d4.hex_9a.Thm_Formalism_L2_Col_rowTy_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (φ : DecoSet X.E (R.N R.m - 1) ∅ (rowSG Pr sel mu) → VV X.K W.sgTrue) :
    φ ∈ (mtildeGSD W Ch sel mu P).EqFun ↔ ∃ hφ : φ ∈ (mtildeKGSD W Ch sel mu).EqFun,
      ∀ a : ↥P.grp, g0HatRepEqFunX W Ch sel mu a.1 ⟨φ, hφ⟩ = ((P.chr a : X.Kˣ) : X.K) • (⟨φ, hφ⟩ : (mtildeKGSD W Ch sel mu).EqFun) := by
  refine (mem_EqFun_split (rowVal W (rowSG Pr sel mu)) (rowTy_split Ch sel mu P).inv φ).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => Subtype.ext ?_⟩
    have := h2 ⟨a.1, a.2⟩
    rw [P.inv_chr a, inv_inv] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => ?_⟩
    have := congrArg Subtype.val (h2 ⟨a.1, a.2⟩)
    rw [P.inv_chr ⟨a.1, a.2⟩, inv_inv]
    exact this
end Formalism.L2.Col
