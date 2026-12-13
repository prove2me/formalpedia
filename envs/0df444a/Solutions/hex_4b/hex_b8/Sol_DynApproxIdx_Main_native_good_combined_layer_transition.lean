-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_combined_layer_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T08:42:17.833014+00:00
-- url     : https://prove2.me/submissions/03be74e1-ee87-4c94-abec-cd49b4a8cddb

import Definitions.hex_a1.hex_6b.Def_DynApproxIdx_Main_NativeGoodCombinedLayerTransition
import Theorems.hex_2b.hex_c8.Thm_DynApproxIdx_Main_native_good_global_parse_layer_transition

open DynApproxIdx.Main
open NativeGoodCombinedLayerTransition NativeGoodCombinedTextImage
open NativeGoodGlobalDictionaryImage NativeGoodGlobalParseLayerTransition
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeParseLevelsNoLetter
open NativeParseLevelsKeep NativeParseLevelsSoundAdvance NativePatchRelay NativePatchEmission
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open SignatureProvenance SignatureArena RangeTree.RAM

theorem solution :
    NativeGoodCombinedLayerTransition.Spec := by
  intro bits sc M X E N C D H U σ B ops arenas es ts coins m parseTop rows xs dones decs names
    s d j words p done dec name wo wn root so sn L' L'' u v hCombined hState hParse hu hv hRadix hHeld
    hj hsep hhigh hspace htop hsource houtput hfaithful hTable hRoot hEmitted hPublished hwords
  rcases hHeld with ⟨dictionaryTop, hGlobal, hPlanTop⟩
  have hGlobalCurrent : Holds σ p.radix p.current.top (SignatureArena.observe u) := by
    simpa [hRadix, ← hPlanTop, hu] using hGlobal
  have hGlobalParseTop : Holds σ p.radix parseTop (SignatureArena.observe u) := by
    simpa [← htop] using hGlobalCurrent
  have hRootU : p.root = (SignatureArena.observe u).mem (header + 9) := by
    simpa [hu, hState] using hRoot
  have huState : SignatureArena.observe u = s := hu.trans hState
  have hRootS : p.root = s.mem (header + 9) := by
    simpa [huState] using hRootU
  have hTableParse : optionPlaced p.radix (RangeTree.RAM.cap σ) parseTop s (header + 9) p.dictionary ∧
      NumericParsePass.models p.dictionary p.vocabulary ∧
      (∀ i ∈ SignatureProvenance.optional s (header + 9) p.dictionary, 160 ≤ i) := by
    simpa [← htop] using hTable
  have hStep := native_good_global_parse_layer_transition
    σ D H parseTop U ops arenas rows xs dones decs names s d j words p done dec name
    wo wn root so sn L' L'' u v (hState ▸ hParse) hGlobalParseTop huState hv hj hsep hhigh hspace htop
    hsource houtput hfaithful hTableParse hRootS hEmitted hPublished hwords
  rcases hTable with ⟨hPlaced, hModel, hFloor⟩
  have hStep' := hStep
  refine ⟨hStep'.1, ?_⟩
  simpa [hRadix, ← hPlanTop, htop, hwords, hv, Nat.add_assoc] using hStep'.2

