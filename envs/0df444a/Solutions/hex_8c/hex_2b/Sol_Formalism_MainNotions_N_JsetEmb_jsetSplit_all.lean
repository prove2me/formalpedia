-- Prove2me | solution 1 for Formalism.MainNotions.N.JsetEmb.jsetSplit_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:50.267059+00:00
-- url     : https://prove2.me/submissions/e9e0ea66-50d9-42a5-93f7-3a7b880a4873

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Theorems.hex_b2.hex_d9.Thm_Formalism_MainNotions_N_JsetEmb_jump_exists_of_filtration_strict
import Theorems.hex_c1.hex_38.Thm_Formalism_MainNotions_N_JsetEmb_card_emb_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module
namespace Formalism.MainNotions.N.JsetEmb
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (a : ℤ),
    a ∈ Formalism.MainNotions.LocalSituation.Jset (Formalism.MainNotions.LocalSituation.sit D.loc HW l (D.locA l) K s LL h) Y →
    ∃ τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, IsJumpV ((D.loc l).PD K) Y.ρ τ a := by
  intro D HW l _ K s LL h Y a ha
  have hc := card_emb_good h
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have : Finite (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact Module.finrank_pos.ne')
  letI := Fintype.ofFinite (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
  exact jump_exists_of_filtration_strict ((D.loc l).PD K) (by rw [Fintype.card_eq_nat_card, hc]) Y.ρ a ha
end Formalism.MainNotions.N.JsetEmb
