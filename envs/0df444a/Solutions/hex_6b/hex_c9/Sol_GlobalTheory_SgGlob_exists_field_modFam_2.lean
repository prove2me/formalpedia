-- Prove2me | solution 2 for GlobalTheory.SgGlob.exists_field_modFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:24.397125+00:00
-- url     : https://prove2.me/submissions/c090fe3d-6370-4108-b723-84ac15a4df98

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_d2.hex_4d.Thm_GlobalTheory_SgGlob_nonempty_modFam
import Theorems.hex_9c.hex_c0.Thm_Formalism_MainNotions_Inhab_arith_nonempty
import Theorems.hex_de.hex_98.Thm_Formalism_MainNotions_Inhab_exists_one_mod
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
namespace GlobalTheory.SgGlob
theorem _root_.solution : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E)
    (_ : StarRing E) (_ : Algebra F E) (hc : Formalism.BasicNotions.CMData F E) (g₁ g₂ : ℕ),
    Nonempty (ModFam F E hc.sig g₁ g₂) := by
  obtain ⟨A⟩ := Formalism.MainNotions.Inhab.arith_nonempty 0 (4 * (2 * 0 + 15) * 9 + 1)
  let H := Formalism.MainNotions.Inhab.hostOf A 0 0 0
  have hq : H.q.Prime := H.hyp.1
  have hd : H.d.Prime := H.hyp.2.1
  have hM : 1 < H.QS * H.q * H.d :=
    lt_of_lt_of_le hd.one_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos H.QS_pos hq.pos))
  obtain ⟨g₁, -, h₁, m₁⟩ := Formalism.MainNotions.Inhab.exists_one_mod _ 0 (by omega : H.QS * H.q * H.d ≠ 0)
  obtain ⟨g₂, l₂, h₂, m₂⟩ := Formalism.MainNotions.Inhab.exists_one_mod _ g₁ (by omega : H.QS * H.q * H.d ≠ 0)
  have hs : ∀ g : ℕ, g.Prime → g ≡ 1 [MOD H.QS * H.q * H.d] →
      ((Ideal.span {(g : ℤ)}).primesOver (𝓞 H.E)).ncard = Module.finrank ℚ H.E := fun g hg m => by
    rw [← GlobalTheory.HostSplit.ncard_placesOver H.E hg]
    exact (GlobalTheory.HostSplit.split_of_one_mod _ H g hg (Eq.trans m (Nat.mod_eq_of_lt hM))).1
  exact ⟨H.F, H.E, _, _, _, _, H.cmStar, _, GlobalTheory.Mem.host_cmData _ H, g₁, g₂,
    @nonempty_modFam _ _ _ _ _ _ H.cmStar _ _ _ _ h₁ h₂ l₂.ne (hs _ h₁ m₁) (hs _ h₂ m₂)⟩
end GlobalTheory.SgGlob
