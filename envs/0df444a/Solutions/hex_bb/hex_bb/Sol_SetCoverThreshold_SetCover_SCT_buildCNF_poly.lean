-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.buildCNF_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.974646+00:00
-- url     : https://prove2.me/submissions/d0a7ba81-9731-4ccf-a364-e6fcf9f580c2

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PYPOLY

open CookPvsNP Turing.MultiTapeTM

abbrev encLit : (Bool × ℕ) ↪ List Bool := encPair encBool encUnary
abbrev encC : List (Bool × ℕ) ↪ List Bool := encList encLit
abbrev encF : List (List (Bool × ℕ)) ↪ List Bool := encList encC

theorem isTaut_poly : ComputableTidilyInPolyTime isTaut encC encBool := by
  unfold isTaut
  fun_prop

theorem beq_lit (a b : Bool × ℕ) : (a == b) = (a.1 == b.1 && a.2 == b.2) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, Prod.ext_iff]

theorem eraseDups_eq (C : List (Bool × ℕ)) :
    C.eraseDups = C.eraseDupsBy (fun a b => a.1 == b.1 && a.2 == b.2) := by
  unfold List.eraseDups
  congr 1


theorem erase_poly : ComputableInPolyTime (fun C : List (Bool × ℕ) => C.eraseDups) encC encC := by
  simp only [eraseDups_eq]
  exact ComputableInPolyTime.eraseDupsByWithInput
    (r := fun (_ : List (Bool × ℕ)) (a b : Bool × ℕ) => a.1 == b.1 && a.2 == b.2)
    (encA := encLit) (ComputableInPolyTime.id') (by fun_prop)


@[fun_prop]
theorem erase_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (Bool × ℕ)}
    (hf : ComputableTidilyInPolyTime f encIn encC) :
    ComputableTidilyInPolyTime (fun x => (f x).eraseDups) encIn encC :=
  erase_poly.tidy.comp hf

@[fun_prop]
theorem isTaut_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (Bool × ℕ)}
    (hf : ComputableTidilyInPolyTime f encIn encC) :
    ComputableTidilyInPolyTime (fun x => isTaut (f x)) encIn encBool :=
  isTaut_poly.comp hf

theorem normCNF_poly : ComputableTidilyInPolyTime normCNF encF encF := by
  unfold normCNF
  fun_prop

@[fun_prop]
theorem normCNF_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CNF}
    (hf : ComputableTidilyInPolyTime f encIn encF) :
    ComputableTidilyInPolyTime (fun x => normCNF (f x)) encIn encF :=
  normCNF_poly.comp hf

/-- implementation of `nextOcc` on the occurrence list. -/
def nxt (vs : List ℕ) (j : ℕ) : ℕ :=
  if vs.getD j 0 ∈ vs.drop (j + 1) then j + 1 + (vs.drop (j + 1)).idxOf (vs.getD j 0)
  else vs.idxOf (vs.getD j 0)

theorem findIdx?_beq (l : List ℕ) (v : ℕ) :
    (l.findIdx? fun u => u == v) = if v ∈ l then some (l.idxOf v) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.findIdx?_cons, List.idxOf_cons, ih]
    by_cases hav : a = v
    · subst hav; simp
    · have : (a == v) = false := by simpa using hav
      simp only [this, Bool.false_eq_true, ite_false, List.mem_cons]
      by_cases hv : v ∈ l
      · simp [hv]
      · simp [hv, Ne.symm hav]

theorem nextOcc_eq (F : CNF) (j : ℕ) : nextOcc F j = nxt (occVars F) j := by
  unfold nextOcc nxt
  simp only [findIdx?_beq]
  split_ifs <;> simp

theorem nxt_poly : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => nxt p.1 p.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold nxt
  fun_prop

@[fun_prop]
theorem nxt_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ} {g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn (encList encUnary))
    (hg : ComputableTidilyInPolyTime g encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nxt (f x) (g x)) encIn encUnary :=
  nxt_poly.comp (hf.prod hg)


/-- occurrence list of a (doubled) formula. -/
def occD (D : List (List (Bool × ℕ))) : List ℕ := D.flatMap fun C => C.map Prod.snd

theorem occD_poly : ComputableTidilyInPolyTime occD encF (encList encUnary) := by
  unfold occD
  fun_prop

@[fun_prop]
theorem occD_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CNF}
    (hf : ComputableTidilyInPolyTime f encIn encF) :
    ComputableTidilyInPolyTime (fun x => occD (f x)) encIn (encList encUnary) :=
  occD_poly.comp hf

def cycD (V : List ℕ) : List (List (Bool × ℕ)) :=
  (List.range V.length).flatMap fun j =>
    [[(true, j), (false, nxt V j)], [(false, j), (true, nxt V j)]]

theorem cycD_poly : ComputableTidilyInPolyTime cycD (encList encUnary) encF := by
  unfold cycD
  fun_prop

def derD (D : List (List (Bool × ℕ))) : List (List (Bool × ℕ)) :=
  (List.range D.length).map fun ci =>
    (List.range (D.getD ci []).length).map fun q =>
      (((D.getD ci []).getD q (false, 0)).1, (D.take ci).flatten.length + q)

theorem row_poly : ComputableTidilyInPolyTime
    (fun p : List (List (Bool × ℕ)) × ℕ => p.1.getD p.2 []) (encPair encF encUnary) encC :=
  ComputableTidilyInPolyTime.listGetD (encA := encC) (encL := encF) []

theorem lit_poly : ComputableTidilyInPolyTime
    (fun p : List (Bool × ℕ) × ℕ => p.1.getD p.2 (false, 0)) (encPair encC encUnary) encLit :=
  ComputableTidilyInPolyTime.listGetD (encA := encLit) (encL := encC) (false, 0)

theorem derRow_poly : ComputableTidilyInPolyTime
    (fun p : List (List (Bool × ℕ)) × ℕ =>
      (List.range (p.1.getD p.2 []).length).map fun q =>
        (((p.1.getD p.2 []).getD q (false, 0)).1, (p.1.take p.2).flatten.length + q))
    (encPair encF encUnary) encC := by
  have hrow := row_poly
  have hlen : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × ℕ => (p.1.getD p.2 []).length)
      (encPair encF encUnary) encUnary :=
    (ComputableTidilyInPolyTime.length_list encLit).comp hrow
  have hr := ComputableTidilyInPolyTime.range.comp hlen
  refine ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) hr ?_
  have hrow2 := hrow.comp (ComputableTidilyInPolyTime.fst (encPair encF encUnary) encUnary)
  have hl := lit_poly.comp (hrow2.prod (ComputableTidilyInPolyTime.snd (encPair encF encUnary) encUnary))
  have hoff : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × ℕ => (p.1.take p.2).flatten.length)
      (encPair encF encUnary) encUnary := by fun_prop
  have hoff2 := hoff.comp (ComputableTidilyInPolyTime.fst (encPair encF encUnary) encUnary)
  exact hl.fst'.prod (ComputableTidilyInPolyTime.unary_add.comp
    (hoff2.prod (ComputableTidilyInPolyTime.snd (encPair encF encUnary) encUnary)))

theorem derD_poly : ComputableTidilyInPolyTime derD encF encF := by
  unfold derD
  have hr : ComputableTidilyInPolyTime (fun D : List (List (Bool × ℕ)) => List.range D.length)
      encF (encList encUnary) := by fun_prop
  exact ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) hr derRow_poly

theorem derivedCNF_eq (F : CNF) : derivedCNF F = derD (dblCNF F) := by
  unfold derivedCNF derD
  simp only [List.length_flatten]

theorem cycleCNF_eq (F : CNF) : cycleCNF F = cycD (occD (dblCNF F)) := by
  unfold cycleCNF cycD
  simp only [nextOcc_eq]
  rfl


abbrev encJN : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

theorem gadget_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => gadgetCNF p.1 p.2) encJN encF := by
  unfold gadgetCNF
  dsimp only
  fun_prop

def tri (a b c : ℕ) : List (Bool × ℕ) := [(true, a), (true, b), (true, c)]

theorem tri_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => tri p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encC := by
  unfold tri
  fun_prop

@[fun_prop]
theorem tri_comp {γ : Type} {encIn : γ ↪ List Bool} {f g h : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encUnary)
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => tri (f x) (g x) (h x)) encIn encC :=
  tri_poly.comp (hf.prod (hg.prod hh))

theorem e1_eq (z w : ℕ) : e1Block z w =
    [tri z w (w + 1), tri (w + 1) (w + 2) (w + 3), tri (w + 1) (w + 2) (w + 3),
      tri w (w + 2) (w + 3), tri w (w + 2) (w + 3), tri w (w + 1) (w + 3), tri w (w + 1) (w + 2)] :=
  rfl

theorem e1_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => e1Block p.1 p.2) encJN encF := by
  simp only [e1_eq]
  fun_prop

@[fun_prop]
theorem e1_comp {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => e1Block (f x) (g x)) encIn encF := by
  have h := e1_poly.comp (hf.prod hg)
  exact h

theorem filler_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => fillerCNF p.1 p.2) encJN encF := by
  unfold fillerCNF
  dsimp only
  fun_prop


/-- padding bits of a prefix: their count is `padOff`. -/
def pbits (S : List (List (Bool × ℕ))) : List Bool :=
  S.flatMap fun C => List.replicate (3 - C.length) true

theorem pbits_poly : ComputableTidilyInPolyTime pbits encF (encList encBool) := by
  unfold pbits
  fun_prop

@[fun_prop]
theorem pbits_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (List (Bool × ℕ))}
    (hf : ComputableTidilyInPolyTime f encIn encF) :
    ComputableTidilyInPolyTime (fun x => pbits (f x)) encIn (encList encBool) := by
  have h := pbits_poly.comp hf
  exact h

theorem pbits_length (S : List (List (Bool × ℕ))) :
    (pbits S).length = (S.map fun C => 3 - C.length).sum := by
  unfold pbits
  simp only [List.length_flatMap, List.length_replicate]

theorem padOff_eq (S : CNF) (s : ℕ) : padOff S s = (pbits (S.take s)).length := by
  unfold padOff; rw [pbits_length]

theorem padTotal_eq (S : CNF) : padTotal S = (pbits S).length := by
  unfold padTotal; rw [pbits_length]

def padD (J : ℕ) (S : List (List (Bool × ℕ))) : List (List (Bool × ℕ)) :=
  (List.range S.length).map fun s =>
    S.getD s [] ++ (List.range (3 - (S.getD s []).length)).map fun i =>
      (false, J + (pbits (S.take s)).length + i)

theorem paddedCNF_eq (J : ℕ) (S : CNF) : paddedCNF J S = padD J S := by
  unfold paddedCNF padD
  simp only [padOff_eq]

abbrev encJS : ℕ × List (List (Bool × ℕ)) ↪ List Bool := encPair encUnary encF

theorem padRow_poly : ComputableTidilyInPolyTime
    (fun p : (ℕ × List (List (Bool × ℕ))) × ℕ =>
      p.1.2.getD p.2 [] ++ (List.range (3 - (p.1.2.getD p.2 []).length)).map fun i =>
        (false, p.1.1 + (pbits (p.1.2.take p.2)).length + i))
    (encPair encJS encUnary) encC := by
  have hrow : ComputableTidilyInPolyTime
      (fun p : (ℕ × List (List (Bool × ℕ))) × ℕ => p.1.2.getD p.2 [])
      (encPair encJS encUnary) encC := by
    have h := row_poly.comp
      ((ComputableTidilyInPolyTime.fst encJS encUnary).snd'.prod
        (ComputableTidilyInPolyTime.snd encJS encUnary))
    exact h
  have hlen := (ComputableTidilyInPolyTime.length_list encLit).comp hrow
  have hr := ComputableTidilyInPolyTime.range.comp
    (ComputableTidilyInPolyTime.unary_sub.comp
      ((ComputableTidilyInPolyTime.const (encIn := encPair encJS encUnary) 3).prod hlen))
  have hoff : ComputableTidilyInPolyTime
      (fun p : (ℕ × List (List (Bool × ℕ))) × ℕ => p.1.1 + (pbits (p.1.2.take p.2)).length)
      (encPair encJS encUnary) encUnary := by fun_prop
  have hm : ComputableTidilyInPolyTime
      (fun p : (ℕ × List (List (Bool × ℕ))) × ℕ =>
        (List.range (3 - (p.1.2.getD p.2 []).length)).map fun i =>
          (false, p.1.1 + (pbits (p.1.2.take p.2)).length + i))
      (encPair encJS encUnary) encC := by
    refine ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) hr ?_
    have h2 := hoff.comp (ComputableTidilyInPolyTime.fst (encPair encJS encUnary) encUnary)
    exact (ComputableTidilyInPolyTime.const false).prod (ComputableTidilyInPolyTime.unary_add.comp
      (h2.prod (ComputableTidilyInPolyTime.snd (encPair encJS encUnary) encUnary)))
  exact ComputableTidilyInPolyTime.listAppend' hrow hm

theorem padD_poly : ComputableTidilyInPolyTime (fun p : ℕ × List (List (Bool × ℕ)) => padD p.1 p.2)
    encJS encF := by
  unfold padD
  have hr : ComputableTidilyInPolyTime
      (fun p : ℕ × List (List (Bool × ℕ)) => List.range p.2.length) encJS (encList encUnary) := by
    fun_prop
  exact ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) hr padRow_poly


def shortI (D : List (List (Bool × ℕ))) : List (List (Bool × ℕ)) := derD D ++ cycD (occD D)

theorem shortI_poly : ComputableTidilyInPolyTime shortI encF encF := by
  unfold shortI
  exact ComputableTidilyInPolyTime.listAppend' derD_poly (cycD_poly.comp occD_poly)

theorem shortCNF_eq (F : CNF) : shortCNF F = shortI (dblCNF F) := by
  unfold shortCNF shortI
  rw [derivedCNF_eq, cycleCNF_eq]

def tailI (p : ℕ × List (List (Bool × ℕ))) : List (List (Bool × ℕ)) :=
  padD p.1 p.2 ++ gadgetCNF p.1 (pbits p.2).length ++ fillerCNF p.1 (pbits p.2).length

theorem tailI_poly : ComputableTidilyInPolyTime tailI encJS encF := by
  unfold tailI
  have hJ := ComputableTidilyInPolyTime.fst encUnary encF
  have hh : ComputableTidilyInPolyTime (fun p : ℕ × List (List (Bool × ℕ)) => (pbits p.2).length)
      encJS encUnary := by fun_prop
  have hg := gadget_poly.comp (hJ.prod hh)
  have hf := filler_poly.comp (hJ.prod hh)
  exact ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' padD_poly hg) hf

def buildI (F : List (List (Bool × ℕ))) : List (List (Bool × ℕ)) :=
  if (normCNF F).isEmpty then defaultCNF else
    tailI ((occD (normCNF F ++ normCNF F)).length, shortI (normCNF F ++ normCNF F))

theorem buildCNF_eq (F : CNF) : buildCNF F = buildI F := by
  unfold buildCNF buildI
  have h1 : (normCNF F = []) ↔ (normCNF F).isEmpty = true := List.isEmpty_iff.symm
  by_cases h : normCNF F = []
  · rw [if_pos h, if_pos (h1.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]
    unfold tailI
    dsimp only
    rw [shortCNF_eq, paddedCNF_eq, padTotal_eq]
    rfl

theorem buildI_poly : ComputableTidilyInPolyTime buildI encF encF := by
  unfold buildI
  have hD : ComputableTidilyInPolyTime (fun F : List (List (Bool × ℕ)) => normCNF F ++ normCNF F)
      encF encF := ComputableTidilyInPolyTime.listAppend' normCNF_poly normCNF_poly
  have hJ := (ComputableTidilyInPolyTime.length_list encUnary).comp (occD_poly.comp hD)
  have hS := shortI_poly.comp hD
  have ht := tailI_poly.comp (hJ.prod hS)
  have hc := (ComputableTidilyInPolyTime.listIsEmpty' encC).comp normCNF_poly
  exact ComputableTidilyInPolyTime.cond hc (ComputableTidilyInPolyTime.const _) ht

end SetCoverThreshold.SetCover.SCT.P_PYPOLY

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem buildCNF_poly_pf : ComputableInPolyTime buildCNF
    (encList (encList (encPair encBool encUnary))) (encList (encList (encPair encBool encUnary))) := by
  have h : buildCNF = P_PYPOLY.buildI := funext P_PYPOLY.buildCNF_eq
  rw [h]
  exact ComputableInPolyTime.of_tidy P_PYPOLY.buildI_poly


end SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution : ComputableInPolyTime buildCNF (encList (encList (encPair encBool encUnary))) (encList (encList (encPair encBool encUnary))) := by
  apply SetCoverThreshold.SetCover.SCT.buildCNF_poly_pf <;> assumption
