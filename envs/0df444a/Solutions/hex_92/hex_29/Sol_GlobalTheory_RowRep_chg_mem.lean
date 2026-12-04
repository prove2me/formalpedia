-- Prove2me | solution 1 for GlobalTheory.RowRep.chg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:02.203729+00:00
-- url     : https://prove2.me/submissions/abd054e7-0111-4aab-869e-d4011f912d14

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometry
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_RowRep_chg_e
import Theorems.hex_f6.hex_0c.Thm_GlobalTheory_RowRep_chg_f
import Theorems.hex_94.hex_a6.Thm_GlobalTheory_RowRep_chg_perp
import Theorems.hex_0a.hex_ab.Thm_GlobalTheory_RowRep_pj_mem_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.RowRep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f f' : Fin r → S.V}
  (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  (hff' : ∀ a b, S.hT (f' a) (f' b) = 0)
  (hef' : ∀ a b, S.hT (e a) (f' b) = if a = b then 1 else 0)
  {σ : S.V ≃ₗ[E] S.V} (hσ : σ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
  (hX' : ∀ x ∈ Submodule.span E (Set.range e), σ.symm x ∈ Submodule.span E (Set.range e))
include hee hff hef hff' hef'
namespace GlobalTheory.RowRep
theorem _root_.solution (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) {Λ L Λ' L' : Submodule (𝓞 E) S.V}
    (hΛ : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
    (hLp : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0)
    (hΛ' : Λ' = latSpan aa e ⊔ L' ⊔ latSpan (fun a => (aa a)⁻¹) f')
    (hLp' : ∀ x ∈ L', ∀ a, S.hT (e a) x = 0 ∧ S.hT (f' a) x = 0)
    (hσΛ : ∀ v ∈ Λ', σ v ∈ Λ) (v : S.V) (hv : v ∈ Λ') : chg e f f' σ v ∈ Λ := by
  have hXΛ : latSpan aa e ≤ Λ := by rw [hΛ]; exact le_sup_left.trans le_sup_left
  have hLΛ : L ≤ Λ := by rw [hΛ]; exact le_sup_right.trans le_sup_left
  have hYΛ : latSpan (fun a => (aa a)⁻¹) f ≤ Λ := by rw [hΛ]; exact le_sup_right
  have hL'Λ' : L' ≤ Λ' := by rw [hΛ']; exact le_sup_right.trans le_sup_left
  have h : Λ' ≤ Λ.comap ((chg e f f' σ).restrictScalars (𝓞 E)) := by
    conv_lhs => rw [hΛ']
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [latSpan, Submodule.span_le]
      rintro _ ⟨a, x, hx, rfl⟩
      show chg e f f' σ (x • e a) ∈ Λ
      rw [map_smul, chg_e hee hef']
      exact hXΛ (Submodule.subset_span ⟨a, x, hx, rfl⟩)
    · intro l hl
      show chg e f f' σ l ∈ Λ
      rw [chg_perp l (hLp' l hl)]
      exact hLΛ (pj_mem_L hee hff hef aa hΛ hLp _ (hσΛ l (hL'Λ' hl)))
    · rw [latSpan, Submodule.span_le]
      rintro _ ⟨a, x, hx, rfl⟩
      show chg e f f' σ (x • f' a) ∈ Λ
      rw [map_smul, chg_f hff' hef']
      exact hYΛ (Submodule.subset_span ⟨a, x, hx, rfl⟩)
  exact h hv
end GlobalTheory.RowRep
