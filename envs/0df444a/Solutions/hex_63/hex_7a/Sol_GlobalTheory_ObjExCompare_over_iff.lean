-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.over_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:00.325861+00:00
-- url     : https://prove2.me/submissions/9660f5c7-5c00-4707-8dac-6aef45f371fd

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_dc.hex_59.Thm_GlobalTheory_ObjExCompare_hostArith_of
import Theorems.hex_16.hex_da.Thm_GlobalTheory_ObjExCompare_T_modEq
import Theorems.hex_86.hex_44.Thm_GlobalTheory_ObjExCompare_level_of_arithData
import Theorems.hex_3c.hex_36.Thm_GlobalTheory_ObjExCompare_codeEquiv_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {C : FC} {s : Scale} {H : Host R} {q0 : ℕ} {bs : R.A → R.A → R.A}
    (hH : ArithData C s H q0 bs) (a b : ℕ → ℤ) {M : ℕ} (c : Fin M → Fin (R.k - 2) → Bool) (hc : Function.Injective c)
    (off : ℕ → ℕ → ℝ) (u0 : R.A) (p : Pt C) :
    (∃ T : codeOf c hc → ℕ, Over p s H hH.ccK_eq bs a b (codeOf c hc) off u0 T) ↔
      p.L.sc = s ∧ HostArith p.D.host ∧ p.From H (fun t => a t.val) (fun t => b t.val) c u0.val ∧ BsTie p bs ∧
        (∀ (j : ℕ) (t : G.HH p.D), p.ta.Gx.off j (false, t) = off j t.val) ∧ ExactHost p H u0.val := by
  constructor
  · rintro ⟨T, ⟨hcp, hh⟩, hs, hbs, hoff, hw, e, he, hT⟩
    have hR : p.D.R = R := congrArg Sigma.fst hh
    subst hR
    have hD : p.D.host = hostAt H hH.ccK_eq u0 (Finset.univ.image T) hcp := eq_of_heq (Sigma.mk.inj hh).2
    have hmod := T_modEq p.D
    refine ⟨hs, ?_, ⟨rfl, by rw [hD]; rfl, by rw [hD]; rfl, by rw [hD]; rfl, by rw [hD]; rfl, by rw [hD]; rfl, by rw [hD]; rfl,
      by rw [hD]; rfl, by rw [hD]; exact Finset.subset_union_left, by rw [hD]; rfl, fun l => ?_, fun t t' ht => ?_,
      ⟨e.trans (codeEquiv c hc).symm, fun u l => ?_⟩, by rw [hD]; rfl⟩, hbs, hoff, hH.ccK_eq, Finset.univ.image T, hcp, fun l => ?_, ?_⟩
    · rw [hD] at hmod ⊢
      refine hostArith_of _ (fun i => ?_) fun l hl => ?_
      · obtain ⟨π, a1, a2, -⟩ := hH.2.2.2.2.2.2.2.2.1 i
        exact ⟨π, a1, a2⟩
      · rcases Finset.mem_union.1 hl with hl | hl
        · exact level_of_arithData hH l hl
        · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hl
          obtain ⟨u, rfl⟩ := e.surjective w
          rw [← hT u]
          exact ⟨(p.D.mem u).A.T_prime, hmod u⟩
    · show (frobH p.D.host l).val = _
      rw [hD]
      rfl
    · have := hw t
      rwa [ht] at this
    · split_ifs with hl
      · rw [Equiv.trans_apply, codeEquiv_symm c hc]
        exact he u ⟨l, hl⟩
      · exact dif_neg hl
    · rw [Finset.mem_image]
      refine ⟨fun ⟨w, _, hw⟩ => ?_, fun ⟨u, hu⟩ => ⟨e u, Finset.mem_univ _, by rw [← hT, hu]⟩⟩
      obtain ⟨u, rfl⟩ := e.surjective w
      exact ⟨u, by rw [hT, hw]⟩
    · rw [Formalism.HC.Frame.ofNat_val]
      exact hh
  · rintro ⟨hs, -, ⟨hR, -, -, -, -, -, -, -, -, -, -, hw, ⟨eW, he⟩, -⟩, hB, hoff, hK, S, hcp, hS, hh⟩
    rw [Formalism.HC.Frame.ofNat_val] at hh
    subst hR
    set e := eW.trans (codeEquiv c hc) with hedef
    refine ⟨fun w => (p.D.mem (e.symm w)).A.T, ?_, hs, hB, hoff, fun t => hw t _ rfl, e, fun u l => ?_,
      fun u => congrArg (fun v => (p.D.mem v).A.T) (e.symm_apply_apply u).symm⟩
    · have : S = Finset.univ.image (fun w => (p.D.mem (e.symm w)).A.T) := by
        ext l
        rw [hS, Finset.mem_image]
        exact ⟨fun ⟨u, hu⟩ => ⟨e u, Finset.mem_univ _, by rw [e.symm_apply_apply, hu]⟩, fun ⟨w, _, hw⟩ => ⟨_, hw⟩⟩
      rw [← this]
      exact ⟨hcp, hh⟩
    · rw [he u l.1, dif_pos l.2]
      rfl
end GlobalTheory.ObjExCompare
