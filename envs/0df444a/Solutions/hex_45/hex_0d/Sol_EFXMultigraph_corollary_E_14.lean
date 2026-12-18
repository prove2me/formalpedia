-- Prove2me | solution 1 for EFXMultigraph.corollary_E_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:54.396303+00:00
-- url     : https://prove2.me/submissions/903f61ed-d6e6-4073-9f1c-05fecfbea5f4

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Theorems.hex_f9.hex_25.Thm_EFXMultigraph_lemma_E_1
import Theorems.hex_cd.hex_e4.Thm_EFXMultigraph_caseD_noResent_poly
import Theorems.hex_8f.hex_30.Thm_EFXMultigraph_caseD_setup_exists
import Theorems.hex_71.hex_bc.Thm_EFXMultigraph_caseD_spanning_poly
import Theorems.hex_b4.hex_51.Thm_EFXMultigraph_caseD_E5_poly
import Theorems.hex_a4.hex_f1.Thm_EFXMultigraph_caseD_d0_poly
import Theorems.hex_b0.hex_ff.Thm_EFXMultigraph_caseD_dual_poly
import Theorems.hex_7e.hex_8a.Thm_EFXMultigraph_caseD_ge2_poly
import Theorems.hex_40.hex_5b.Thm_EFXMultigraph_caseD_d1_poly
import Theorems.hex_e2.hex_1c.Thm_EFXMultigraph_caseD_E8_poly
import Theorems.hex_56.hex_54.Thm_EFXMultigraph_caseD_E13_poly

set_option autoImplicit false

open Classical

namespace EFXMultigraph
namespace PKG_E14

/-- The case analysis of Appendix E: every allocation in main case D satisfies the precondition
of one of the polynomial-time constructions. -/
theorem cover {n m : ℕ} (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m)
    (hX : InMainCaseD U X) :
    (InMainCaseD U X ∧ ∀ x y : Fin n, ¬ Resents U X x y) ∨
    (IsSimpleHeightOne U X ∧ ∃ p : Fin n, ∀ x, x ≠ p → Resents U X p x) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ ¬ CaseDE5Prop U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ d = 0 ∧ CaseDE5Prop U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ ¬ ∀ i : Fin (d + 1), 1 ≤ i.val →
          I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p)) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ l ∧ CaseDE5Prop U X p d q l r ∧ ¬ CaseDDualExplicit U p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ 2 ≤ d) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 1 ∧ 2 ≤ l ∧ CaseDE5Prop U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE8Ineq U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 1 ∧ l = 1 ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r) := by
  by_cases hres : ∃ x y : Fin n, Resents U X x y
  swap
  · left
    exact ⟨hX, fun x y h => hres ⟨x, y, h⟩⟩
  right
  obtain ⟨p, d, q, l, r, hs⟩ := caseD_setup_exists I U X hX hres
  by_cases hl : l = 0
  · left
    refine ⟨hX.1, p, fun x hx => ?_⟩
    obtain ⟨-, -, -, -, -, hcov, hiff, -, -⟩ := hs
    rcases hcov x with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd h hx
    · exact (hiff p (q i)).2 ⟨rfl, i, rfl⟩
    · exact absurd j.isLt (by omega)
  right
  by_cases h5 : CaseDE5Prop U X p d q l r
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, h5⟩
  right
  by_cases hd0 : d = 0
  · left; exact ⟨hX, p, d, q, l, r, hs, hd0, h5⟩
  right
  by_cases h1 : CaseDE1Prop U X p d q
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, h1⟩
  right
  by_cases hdu : CaseDDualExplicit U p d q l r
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, by omega, h5, hdu⟩
  right
  by_cases hd2 : 2 ≤ d
  · left; exact ⟨hX, p, d, q, l, r, hs, hd2⟩
  right
  have hd1 : d = 1 := by omega
  by_cases hl2 : 2 ≤ l
  · left; exact ⟨hX, p, d, q, l, r, hs, hd1, hl2, h5⟩
  right
  have hl1 : l = 1 := by omega
  by_cases h8 : CaseDE8Ineq U X p d q l r
  · right; exact ⟨hX, p, d, q, l, r, hs, hd1, hl1, h1, h5, hdu, h8⟩
  · left; exact ⟨hX, p, d, q, l, r, hs, by omega, by omega, h1, h5, hdu, h8⟩

end PKG_E14
end EFXMultigraph

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseD U X :=
  PolyTimeEFXFrom.mono
    (caseD_noResent_poly.or (caseD_spanning_poly.or (caseD_E5_poly.or (caseD_d0_poly.or
      (lemma_E_1.or (caseD_dual_poly.or (caseD_ge2_poly.or (caseD_d1_poly.or
        (caseD_E8_poly.or caseD_E13_poly)))))))))
    (fun _ _ I U X _ hX => PKG_E14.cover I U X hX)
