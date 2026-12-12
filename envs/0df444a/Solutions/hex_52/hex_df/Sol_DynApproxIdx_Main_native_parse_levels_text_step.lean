-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T03:17:33.725358+00:00
-- url     : https://prove2.me/submissions/e034940f-5df7-4014-bdbb-3a88db9602e0

import Definitions.hex_41.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsTextStep
import Theorems.hex_c4.hex_9d.Thm_DynApproxIdx_Main_native_parse_levels_layer_semantics
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextStep
open DynApproxIdx.Main.NativeParseLevelsLayerSemantics
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.NativeEditLayerMeaning
open DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.MeasuredSequence

private theorem fromList_sound_flat (f : FragmentPass) :
    ∀ ys : List ParseSymbol,
      Sound (ops f) (fromList f ys) ∧ flatten (fromList f ys)=ys := by
  intro ys
  induction ys with
  | nil =>
      constructor
      · intro t ht
        simp [fromList] at ht
      · rfl
  | cons a ys ih =>
      change Sound (ops f) (splice (ops f) (fromList f ys) 0 0 (some (tip (ops f) a)) ) ∧
        flatten (splice (ops f) (fromList f ys) 0 0 (some (tip (ops f) a))) = a :: ys
      have hone : ∀ z, info f [z] = (ops f).single z := by intro z; rfl
      have hadd : ∀ u v, info f (u ++ v) = combine f (info f u) (info f v) := by
        intro u v
        have h := measured_parse_fragment_endpoints f none (by intro t ht; cases ht) 0
        exact h.2.2.1 u v
      have hs := measured_sequence_splice ParseSymbol Info (ops f) (info f) hone hadd
      have htips : Sound (ops f) (some (tip (ops f) a)) := by
        intro t ht
        simp only [Sound] at *
        simp [tip] at ht
        subst t
        exact Good.leaf a
      have h := hs.1 (fromList f ys) (some (tip (ops f) a)) 0 0 ih.1 htips
      constructor
      · exact h.1
      · have h' : flatten (splice (ops f) (fromList f ys) 0 0 (some (tip (ops f) a))) =
            a :: flatten (fromList f ys) := by simpa [flatten, tip, Tree.contents] using h.2
        rw [h', ih.2]

private theorem levelStep_flat {f : FragmentPass} {t : Seq ParseSymbol Info} {p : Patch}
    {before after : List ParseSymbol}
    (hs : Sound (ops f) t) (ht : flatten t=before) (hp : applies p before after) :
    flatten (levelStep f t p).1 = after := by
  rcases hp with ⟨a,b,ha,hx,hy⟩
  have hone : ∀ z, info f [z] = (ops f).single z := by intro z; rfl
  have hadd : ∀ u v, info f (u ++ v) = combine f (info f u) (info f v) := by
    intro u v
    have h := measured_parse_fragment_endpoints f none (by intro q hq; cases hq) 0
    exact h.2.2.1 u v
  have hsp := measured_sequence_splice ParseSymbol Info (ops f) (info f) hone hadd
  have hnew := fromList_sound_flat f p.new
  have hresult := hsp.1 t (fromList f p.new) p.start p.old.length hs hnew.1
  rw [levelStep, hresult.2, ht, hnew.2]
  rw [hx, ← ha]
  simp [hy]

theorem solution : NativeParseLevelsTextStep.Spec := by
  intro ops arenas D H top U rows xs dones decs names state j p edit before after
    himage hj hop horiginal hdecode haligned happly hbefore
  rcases haligned with ⟨hsound, htree, hcut, hbeforeTokens, hafterTokens, hbeforeLen, hremove, hrows⟩
  have hsem := native_parse_levels_layer_semantics ops arenas D H top U rows xs dones decs names state
    j p edit himage hj hop horiginal hdecode hcut hbeforeTokens hafterTokens hbeforeLen hremove hrows
  rw [hsem.2.1]
  exact levelStep_flat hsound hbefore happly
