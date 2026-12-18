-- Prove2me | solution 1 for EFXMultigraph.caseD_d0_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:23.417562+00:00
-- url     : https://prove2.me/submissions/de25fa5a-775a-4e73-b5c3-c135e3061dec

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_ba.hex_d0.Thm_EFXMultigraph_observation_E_3
import Theorems.hex_71.hex_bc.Thm_EFXMultigraph_caseD_spanning_poly

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKGEB

open EFXMultigraph

/-- Update D before `Choose`, computed from the raw table `a`. -/
noncomputable def updDR {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (p qk : Fin n) : Alloc n m :=
  Function.update (Function.update X p (a p qk)) qk ∅

/-- Update D (with `Choose` computed by `choose_poly`) followed by a parametrised
polynomial-time construction. -/
lemma updD4 {P₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (h2 : PolyTimeEFXFrom4 P₂) :
    PolyTimeEFXFrom4 (fun n m I U X p qk h k =>
      ∀ Xhat, UpdateDResult U X p qk Xhat → P₂ n m I U Xhat h k p qk) := by
  obtain ⟨C, pc, hC⟩ := choose_poly
  obtain ⟨A2, p2, hA2⟩ := h2
  refine ⟨fun n m Γ a b X p qk h k => OracleProg.bind (C n m Γ a b (updDR a X p qk) qk)
      (fun B => A2 n m Γ a b (Function.update (updDR a X p qk) qk B) h k p qk),
    pc + p2, fun n m I U X p qk h k hI hP => ?_⟩
  obtain ⟨hch, hcq⟩ := hC n m I U (updDR U.a X p qk) qk
  have hP2 := hP (Function.update (updDR U.a X p qk) qk _) ⟨_, hch, rfl⟩
  obtain ⟨he, hq⟩ := hA2 n m I U _ h k p qk hI hP2
  refine ⟨by simpa using he, ?_⟩
  simp only [OracleProg.queries_bind, Polynomial.eval_add]
  omega

end EFXMultigraph.PKGEB

open EFXMultigraph EFXMultigraph.PKGEB in
theorem solution : PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 0 ∧ CaseDE5Prop U X p d q l r := by
  refine PolyTimeEFXFrom.mono (updD4 (PolyTimeEFXFrom.toFour caseD_spanning_poly)).exists ?_
  rintro n m I U X hI ⟨hD, p, d, q, l, r, hset, rfl, hE5⟩
  refine ⟨p, q (Fin.last 0), p, p, fun Xhat hXhat => ?_⟩
  obtain ⟨hS, -, -, -⟩ := observation_E_3 I hI U X hD.1 p 0 q l r hset Xhat hXhat
  obtain ⟨hr, hp⟩ := hE5.2 Xhat hXhat
  refine ⟨hS, q (Fin.last 0), fun x hx => ?_⟩
  rcases hset.2.2.2.2.2.1 x with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hp
  · have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    exact absurd (congrArg q hi) hx
  · exact hr j
