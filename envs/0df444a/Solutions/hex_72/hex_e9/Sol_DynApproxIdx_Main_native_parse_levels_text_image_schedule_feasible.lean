-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_image_schedule_feasible
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T04:09:52.972505+00:00
-- url     : https://prove2.me/submissions/ac7125aa-feec-4ec8-9180-7195ed23fad4

import Definitions.hex_cf.hex_18.Def_DynApproxIdx_Main_NativeParseLevelsTextImageScheduleFeasible
import Theorems.hex_be.hex_14.Thm_DynApproxIdx_Main_native_parse_levels_schedule_stable
import Theorems.hex_f2.hex_fe.Thm_DynApproxIdx_Main_native_parse_levels_text_effect_feasible
import Theorems.hex_fa.hex_be.Thm_DynApproxIdx_Main_native_parse_levels_text_lift
import Theorems.hex_05.hex_ae.Thm_DynApproxIdx_Main_native_edit_origin_schedule_of_plans

open DynApproxIdx.Main.NativeParseLevelsTextImageScheduleFeasible DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextEffectFeasible DynApproxIdx.Main.NativeParseLevelsTextLift
open DynApproxIdx.Main.NativeRunEditDirectory DynApproxIdx.Main.NativeRunEditDirectoryOrigin DynApproxIdx.Main.NativeEditDirectoryStepOrigin
open DynApproxIdx.Main.NativeEditOriginScheduleOfPlans DynApproxIdx.Main.NativeEditScheduleOfPlans DynApproxIdx.Main.NativeEditLayerMeaning
open DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativePermanentSideArguments DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.NativeLazyParseSide (Cache)
open DynApproxIdx.Main.LocalParseSplice (applies)
open DynApproxIdx.Main.DirectoryParseRepair (highReady minSource)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.MeasuredSequence
open Classical

theorem solution : DynApproxIdx.Main.NativeParseLevelsTextImageScheduleFeasible.Spec := by
  intro w K finish Pending hSteps hHead ps edit j x y s hPending hInvariant
  let Pending' : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → DynBrooks.Config w → Prop :=
    fun ps e l a b c => Pending ps e l a b c ∧ Invariant e l a b c
  have hInvariantStable : ∀ (e : LocalParseSplice.Patch) (l : ℕ) (a b : Tokens)
      (c d : DynBrooks.Config w), Invariant e l a b c → NativeRunEditDirectory.Stable c d →
      Invariant e l a b d := by
    intro e l a b c d hinv hstable
    rcases hinv with ⟨happly, ops, arenas, D, H, top, U, rows, xs, dones, decs, names, himage, hhigh⟩
    have himage' : NativeParseLevels.Image ops arenas D H top U rows xs dones decs names
        (SignatureArena.observe d) := by
      exact native_parse_levels_schedule_stable w ops arenas D H top U rows xs dones decs names c d
        himage.1 hhigh hstable
    exact ⟨happly, ops, arenas, D, H, top, U, rows, xs, dones, decs, names,
      ⟨himage', himage.2⟩, hhigh⟩
  have hSteps' : NativeEditOriginScheduleOfPlans.Steps K
      (fun e d => finish e d ∧ ∃ a b, Invariant e K.H a b d) Pending' := by
    constructor
    · intro e l a b c h
      rcases h with ⟨hPending0, hInv⟩
      obtain ⟨hl, r, hguard, hfinish⟩ := hSteps.1 e l a b c hPending0
      refine ⟨hl, r, hguard, ?_⟩
      intro d hstable
      exact ⟨hfinish d hstable, a, b, hInvariantStable e l a b c d hInv hstable⟩
    · intro p rest e l a b c h
      rcases h with ⟨hPendingHead, hInv⟩
      obtain ⟨hpass, hlayers, htable, haligned, hflat, N, base, W, cache, hready, heffect⟩ :=
        hSteps.2 p rest e l a b c hPendingHead
      refine ⟨hpass, hlayers, htable, haligned, hflat, N, base, W, cache, hready, ?_⟩
      intro d he
      have hPendingTail := heffect d he
      rcases hInv with ⟨happly, ops, arenas, D, H, top, U, rows, xs, dones, decs, names,
        himage, hhigh⟩
      obtain ⟨hi, dec, name, hop, horiginal, hdecode, htop, hU,
          hjH, hHK, hFits⟩ :=
        hHead p rest e l a b c N base W cache ops arenas D H top U rows xs dones decs names
          hPendingHead hready himage hhigh
      have hImageNat : ImageWithSound ops arenas D H top U rows xs dones decs names
          (TemporarySideJournal.observe c) := by
        simpa [SignatureArena.observe, TemporarySideJournal.observe] using himage
      have hImagePlan : ImageWithSound ops arenas D H p.current.top U rows xs dones decs names
          (TemporarySideJournal.observe c) := by
        simpa [htop] using hImageNat
      have hBefore : flatten (asMeasured p p.current.original) = a := hflat.symm
      obtain ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start,
          beforeCommit, commitOut, done, hscan, houtcome, hframe, himageNext, hhighNext,
          hTextNext⟩ := native_parse_levels_text_effect_feasible w K N p W cache c d ops arenas D H U
          rows xs dones decs names l hi dec name e a b hImagePlan hjH hop horiginal hdecode
          haligned happly hBefore hFits he
      have hLift := native_parse_levels_text_lift ops arenas D H top U rows xs dones decs names
        (TemporarySideJournal.observe c) l p e a b hImageNat hjH hop horiginal hdecode
        haligned happly hBefore
      have hApplyNext : applies p.patch (p.op.apply a) (p.op.apply b) := hLift.2.2.2
      have hNextImage : ImageWithSound ops arenas D H (p.current.top+wo+wn+words) U
          (Function.update rows l (NativeParseLevelsAdvance.repairedRow (rows l) (commitOut.mem 54)
            (p.update wo wn).result))
          (Function.update xs l (p.update wo wn).result)
          (Function.update dones (NativeParseInfo.kind (ops l)) done)
          (Function.update decs l dec) (Function.update names l name)
          (TemporarySideJournal.observe d) := himageNext
      have hNextHigh : ∀ mo, highReady (minSource D H)
          (Function.update dones (NativeParseInfo.kind (ops l)) done mo) := hhighNext
      have hInvNext : Invariant p.patch (l+1) (p.op.apply a) (p.op.apply b) d := by
        refine ⟨hApplyNext, ops, arenas, D, H, p.current.top+wo+wn+words, U,
          Function.update rows l (NativeParseLevelsAdvance.repairedRow (rows l) (commitOut.mem 54)
            (p.update wo wn).result), Function.update xs l (p.update wo wn).result,
          Function.update dones (NativeParseInfo.kind (ops l)) done,
          Function.update decs l dec, Function.update names l name, ?_, hNextHigh⟩
        simpa [SignatureArena.observe, TemporarySideJournal.observe] using hNextImage
      exact ⟨hPendingTail, hInvNext⟩
  have hCombined := native_edit_origin_schedule_of_plans w K
    (fun e d => finish e d ∧ ∃ a b, Invariant e K.H a b d) Pending' hSteps'
    ps edit j x y s ⟨hPending, hInvariant⟩
  exact hCombined

