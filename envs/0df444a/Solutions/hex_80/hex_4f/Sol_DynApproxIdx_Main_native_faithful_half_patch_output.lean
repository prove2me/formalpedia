-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_half_patch_output
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:20:47.242338+00:00
-- url     : https://prove2.me/submissions/69b2a24f-8df3-4d01-bcf5-aefc56a8ab35

import Definitions.hex_6a.hex_32.Def_DynApproxIdx_Main_NativeFaithfulHalfPatchOutput
import Theorems.hex_56.hex_ab.Thm_DynApproxIdx_Main_native_faithful_numeric_output

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulHalfPatchOutput
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.NativePatchEmission
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativeInternedParsePass (symbols)
open DynApproxIdx.Main.NumericParsePass (spells pack)

theorem solution : NativeFaithfulHalfPatchOutput.Spec := by
  intro op S a b xs t L ss left right L' side width hop nd nd' pref hin hleft hright sideIn mout sout widthGood sideGood
  subst op
  have kind : NativeParseInfo.kind (FragmentPass.half S)=Pass.pairs := rfl
  have append₂ {α β : Type} (R : α → β → Prop) :
      ∀ {as bs cs ds}, List.Forall₂ R as bs → List.Forall₂ R cs ds →
        List.Forall₂ R (as++cs) (bs++ds) := by
    intro as bs cs ds h1 h2
    induction h1 with
    | nil => simpa using h2
    | @cons a b as bs hab htail ih =>
      simpa using List.Forall₂.cons hab ih
  have hleft' : spells L (one a) (left.toList.map Prod.fst) := by
    cases a with
    | none => cases left <;> simp [edgeMatches, spells, one] at hleft ⊢
    | some x => cases left with
      | none => simp [edgeMatches] at hleft
      | some y =>
        rcases x with ⟨i,e⟩
        rcases y with ⟨z,n⟩
        simp only [edgeMatches] at hleft
        rcases hleft with ⟨hname, _⟩
        simpa [spells, one] using hname
  have hright' : spells L (one b) (right.toList.map Prod.fst) := by
    cases b with
    | none => cases right <;> simp [edgeMatches, spells, one] at hright ⊢
    | some x => cases right with
      | none => simp [edgeMatches] at hright
      | some y =>
        rcases x with ⟨i,e⟩
        rcases y with ⟨z,n⟩
        simp only [edgeMatches] at hright
        rcases hright with ⟨hname, _⟩
        simpa [spells, one] using hname
  have hinput : spells L (narrow a b xs) (left.toList.map Prod.fst ++ ss ++ right.toList.map Prod.fst) := by
    change List.Forall₂ (fun i z => L[i]?=some z) (one a ++ xs ++ one b)
      (left.toList.map Prod.fst ++ ss ++ right.toList.map Prod.fst)
    exact append₂ _ (append₂ _ hleft' hin) hright'
  have hout : spells L' (pack t (items Pass.pairs side (narrow a b xs))).1
      (symbols Pass.pairs S (left.toList.map Prod.fst ++ ss ++ right.toList.map Prod.fst)) := by
    simpa [LocalParseSplice.emit, symbols] using sout
  have result := native_faithful_numeric_output (FragmentPass.half S) L L' t S side
    (narrow a b xs) (left.toList.map Prod.fst ++ ss ++ right.toList.map Prod.fst) width
    nd nd' pref hinput (fun _ => sideIn) mout hout widthGood sideGood
  simpa [kind, NativeParseInfo.kind, NativeNumericFormation.items] using result
