-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.rep_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:04:46.490961+00:00
-- url     : https://prove2.me/submissions/683dac25-717f-4c33-95df-501320c553d6

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_66.hex_f1.Thm_GlobalTheory_CompanionTheory_AltForm_cp_add_left
import Theorems.hex_bf.hex_2d.Thm_GlobalTheory_CompanionTheory_AltForm_In_zsmul
import Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
import Theorems.hex_e3.hex_53.Thm_GlobalTheory_CompanionTheory_AltForm_wd_swap
import Theorems.hex_97.hex_32.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zsmul
import Theorems.hex_d8.hex_22.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_of_cob
import Theorems.hex_ae.hex_cd.Thm_GlobalTheory_CompanionTheory_AltForm_form_eq
import Theorems.hex_8a.hex_15.Thm_GlobalTheory_CompanionTheory_AltForm_ca_coc
import Theorems.hex_21.hex_a1.Thm_GlobalTheory_CompanionTheory_AltForm_cx_mem
import Theorems.hex_62.hex_6d.Thm_GlobalTheory_CompanionTheory_AltForm_cx_dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
variable {d : ℕ} (E : Frame Φ d)
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (hF : IsFil Φ Fil) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) {j q : ℕ}
    {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) (I : Fin (j + 1) → Fin d) (k : Fin j)
    {c : CH.H (gr Fil ((j + 1 + q : ℕ) : ℤ)) (j + 1)}
    (h : Rep (Fil ((j + 1 + q : ℕ) : ℤ)) (Fil (((j + 1 + q : ℕ) : ℤ) + 1)) (E.form σ I x) c) :
    Rep (Fil ((j + 1 + q : ℕ) : ℤ)) (Fil (((j + 1 + q : ℕ) : ℤ) + 1)) (E.form σ (I ∘ Equiv.swap k.castSucc k.succ) x)
      ((-1 : ℤ) • c) := by
  refine Rep.of_cob (Rep.zsmul (-1) h) ?_
  have key := Cob.cp_right (q := q) hF (Nat.add_zero (j + 1)) (wd_swap hF j (fun k => ca E σ (I k)) (fun k => ca_coc E hF σ _) k)
    (cx_mem E σ hx) (cx_dd E hc σ hx)
  rw [cp_add_left] at key
  have e : ∀ X Y : Co Φ.A (j + 1), Y - (-1 : ℤ) • X = X + Y := by
    intro X Y; rw [neg_one_zsmul]; abel
  rw [e, form_eq, form_eq]
  exact key
end GlobalTheory.CompanionTheory.AltForm
