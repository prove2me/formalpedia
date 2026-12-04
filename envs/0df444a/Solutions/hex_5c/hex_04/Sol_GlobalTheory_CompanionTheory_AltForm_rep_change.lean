-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.rep_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:03.993562+00:00
-- url     : https://prove2.me/submissions/cebb8515-4207-4bd8-9f50-bf6f92e0cb4d

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_24.hex_77.Thm_GlobalTheory_CompanionTheory_AltForm_cp_sub_left
import Theorems.hex_20.hex_60.Thm_GlobalTheory_CompanionTheory_AltForm_cp_sub_right
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
import Theorems.hex_2c.hex_bc.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_of_in
import Theorems.hex_6e.hex_f2.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_add
import Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
import Theorems.hex_a0.hex_46.Thm_GlobalTheory_CompanionTheory_AltForm_wd_mem
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_CompanionTheory_AltForm_In_ofJ
import Theorems.hex_ff.hex_28.Thm_GlobalTheory_CompanionTheory_AltForm_wd_change
import Theorems.hex_d8.hex_22.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_of_cob
import Theorems.hex_ae.hex_cd.Thm_GlobalTheory_CompanionTheory_AltForm_form_eq
import Theorems.hex_8a.hex_15.Thm_GlobalTheory_CompanionTheory_AltForm_ca_coc
import Theorems.hex_52.hex_b7.Thm_GlobalTheory_CompanionTheory_AltForm_ca_sub
import Theorems.hex_21.hex_a1.Thm_GlobalTheory_CompanionTheory_AltForm_cx_mem
import Theorems.hex_87.hex_d8.Thm_GlobalTheory_CompanionTheory_AltForm_cx_sub
import Theorems.hex_62.hex_6d.Thm_GlobalTheory_CompanionTheory_AltForm_cx_dd
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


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
theorem _root_.solution (hF : IsFil Φ Fil) (σ σ' : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) {j q : ℕ}
    {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) (I : Fin j → Fin d)
    {c : CH.H (gr Fil ((j + q : ℕ) : ℤ)) j}
    (h : Rep (Fil ((j + q : ℕ) : ℤ)) (Fil (((j + q : ℕ) : ℤ) + 1)) (E.form σ I x) c) :
    Rep (Fil ((j + q : ℕ) : ℤ)) (Fil (((j + q : ℕ) : ℤ) + 1)) (E.form σ' I x) c := by
  refine Rep.of_cob h ?_
  rw [form_eq, form_eq]
  have e : ∀ (u u' : Co Φ.A j) (y y' : Co Φ.A 0), cp (Nat.add_zero j) u' y' - cp (Nat.add_zero j) u y =
      cp (Nat.add_zero j) (u' - u) y' + cp (Nat.add_zero j) u (y' - y) := by
    intro u u' y y'
    rw [cp_sub_left, cp_sub_right]; abel
  rw [e]
  have hw := wd_mem hF j (fun k => ca E σ (I k)) (fun k => ca_coc E hF σ _)
  refine Cob.add (Cob.cp_right (q := q) hF _ (wd_change hF j (fun k => ca E σ (I k)) (fun k => ca E σ' (I k))
    (fun k => cb E σ σ' (I k)) (fun k => ca_coc E hF σ _) (fun k => ca_coc E hF σ' _)
    (fun k => In.ofJ hF fun s => E.mem _ _ _) (fun k => ca_sub E σ σ' _)) (cx_mem E σ' hx) (cx_dd E hc σ' hx))
    (Cob.of_in (In.mulc' hF _ hw.1 (cx_sub E hc σ σ' hx) (by omega)))
end GlobalTheory.CompanionTheory.AltForm
