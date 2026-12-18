-- Prove2me | solution 1 for EFXMultigraph.caseD_ge2_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:54.896331+00:00
-- url     : https://prove2.me/submissions/a4227db6-72fd-42bf-b094-8f6231894f01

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
import Theorems.hex_71.hex_bc.Thm_EFXMultigraph_caseD_spanning_poly
import Theorems.hex_b4.hex_51.Thm_EFXMultigraph_caseD_E5_poly
import Theorems.hex_b0.hex_ff.Thm_EFXMultigraph_caseD_dual_poly
import Theorems.hex_e2.hex_1c.Thm_EFXMultigraph_caseD_E8_poly
import Theorems.hex_ab.hex_ae.Thm_EFXMultigraph_caseD_E9_poly
import Theorems.hex_a5.hex_f4.Thm_EFXMultigraph_caseD_E10_poly

set_option autoImplicit false

open Classical

namespace EFXMultigraph
namespace PKG_E_ge2

theorem cover {n m : ℕ} (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m)
    (hX : InMainCaseD U X) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) (hs : CaseDSetup U X p d q l r) (hd : 2 ≤ d) :
    (IsSimpleHeightOne U X ∧ ∃ p : Fin n, ∀ x, x ≠ p → Resents U X p x) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ ¬ CaseDE5Prop U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ ¬ ∀ i : Fin (d + 1), 1 ≤ i.val →
          I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p)) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ l ∧ CaseDE5Prop U X p d q l r ∧ ¬ CaseDDualExplicit U p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE8Ineq U X p d q l r) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          2 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE9Ineq U X p d q) ∨
    (InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          2 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r ∧ CaseDE9Ineq U X p d q) := by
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
  by_cases h1 : CaseDE1Prop U X p d q
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, h1⟩
  right
  by_cases hdu : CaseDDualExplicit U p d q l r
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, by omega, h5, hdu⟩
  right
  by_cases h8 : CaseDE8Ineq U X p d q l r
  swap
  · left; exact ⟨hX, p, d, q, l, r, hs, by omega, by omega, h1, h5, hdu, h8⟩
  right
  by_cases h9 : CaseDE9Ineq U X p d q
  · right; exact ⟨hX, p, d, q, l, r, hs, hd, by omega, h1, h5, hdu, h8, h9⟩
  · left; exact ⟨hX, p, d, q, l, r, hs, hd, by omega, h1, h5, hdu, h9⟩

end PKG_E_ge2
end EFXMultigraph

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          2 ≤ d :=
  PolyTimeEFXFrom.mono
    (caseD_spanning_poly.or (caseD_E5_poly.or (lemma_E_1.or (caseD_dual_poly.or
      (caseD_E8_poly.or (caseD_E9_poly.or caseD_E10_poly))))))
    (fun _ _ I U X _ ⟨hX, p, d, q, l, r, hs, hd⟩ => PKG_E_ge2.cover I U X hX p d q l r hs hd)
