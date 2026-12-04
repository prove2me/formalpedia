-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:32.448155+00:00
-- url     : https://prove2.me/submissions/c87834fd-1db5-4bc2-a4ef-9e1c2a906bf8

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_CompanionTheory_LocCmp_Fr1
import Theorems.hex_c8.hex_ea.Thm_GlobalTheory_CompanionTheory_LocCmp_mid_bij
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_CompanionTheory_LocCmp_low_bij
import Theorems.hex_d3.hex_a5.Thm_GlobalTheory_CompanionTheory_LocCmp_base
import Theorems.hex_14.hex_f5.Thm_GlobalTheory_CompanionTheory_LocCmp_step
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_46.hex_a2.Thm_CrystallineSemistableComparison_Pb_Cut_criterion_truncation
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution : ∀ (d : ℕ) {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R C'}
    {c : IdF Φ'.A} (m : QMor Φ Φ' c) (Q : Poly Φ) (Q' : Poly Φ') (E : Frame Φ d) (E' : Frame Φ' d)
    (e : E.D ⟶ m.G.obj E'.D) (he : m.Fr E E' e) (b : ℤ → IdF Φ'.A) (h : ∀ r T, c.S T ≤ (b r).S T) (r : ℤ)
    (hQ : Q.Crit (fun _ => IdF.bot _) 0) (hQ' : ∀ r' ≤ r, Q'.Crit b r'),
    (∀ r', r - d ≤ r' → r' ≤ r → Function.Bijective fun x : Φ.A.obj E.D => (m.o (b r') (h r')).τ E'.D ((Φ.A.map e).hom x)) →
    ∀ j, Function.Bijective ((m.o (b r) (h r)).pull j) := by
  intro d
  induction d with
  | zero =>
    intro C C' _ _ Φ Φ' c m Q Q' E E' e he b h r hQ hQ' hyp j
    exact base m E E' e (b r) (h r) (hyp r (by simp) le_rfl) j
  | succ d ih =>
    intro C C' _ _ Φ Φ' c m Q Q' E E' e he b h r hQ hQ' hyp j
    have hcut : ∀ s, s ≤ r → r - (d + 1 : ℕ) ≤ s - d → ∀ j, Function.Bijective ((mid m (b s) (h s) he Q Q').pull j) := by
      intro s hs hs' j
      refine (mid_bij m (b s) (h s) he Q Q' j).1 ?_
      exact ih (m1 m he) (Cut.Q1 (E := E) Q) (Cut.Q1 (E := E') Q') (Cut.E1 E) (Cut.E1 E') (e1 m he) (Fr1 m he)
        (fun r => (b r).res (Cut.U E')) (fun r T => h r T.T) s (Cut.criterion_truncation Q hQ)
        (fun r' hr' => Cut.criterion_truncation Q' (hQ' r' (hr'.trans hs)))
        (fun r' lo hi => hyp r' (by omega) (by omega)) j
    refine (low_bij m (b r) (h r) E E' e j).2 ?_
    exact step m he Q Q' b h r hQ (hQ' r le_rfl) (hQ' _ (by omega))
      (hcut r le_rfl (by push_cast; omega)) (hcut (r - 1) (by omega) (by push_cast; omega)) j
end GlobalTheory.CompanionTheory.LocCmp
