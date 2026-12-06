-- Prove2me | solution 1 for ssc_d1_framed_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:53.086283+00:00
-- url     : https://prove2.me/submissions/8495693f-2ed5-4f75-b142-d07850722edf

import Theorems.hex_e7.hex_2a.Thm_ssc_d1_query_format
import Theorems.hex_e8.hex_93.Thm_ssc_tm_prepare_frame
import Theorems.hex_75.hex_0d.Thm_ssc_tm_frame_agreement
import Theorems.hex_d3.hex_4f.Thm_ssc_d1_vertex_subroutine
import Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence
namespace FramedVertexProof
private theorem widen {q : ℕ} {M : Ssc.Machine q} {lo hi lo' hi' : ℤ} {x y : Ssc.Cfg q × ℤ} {t : ℕ}
    (h : Ssc.Segment M lo hi x t y) (low : lo'≤lo) (high : hi≤hi') : Ssc.Segment M lo' hi' x t y := by
  induction h with
  | stop v within => exact .stop v ⟨low.trans within.1,within.2.trans high⟩
  | cons within step _ ih => exact .cons ⟨low.trans within.1,within.2.trans high⟩ step ih
end FramedVertexProof

theorem solution {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (ev : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) (left : List Ssc.Symbol) (base : ℤ) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    let origin := base+n+1+space
    let hi := max (base+2*n+space+1) (((space:ℤ)+bits)+origin)
    let time := n*(2*(n+space)+6)+3+2*space
    let raw := Ssc.copyCfg 0 .blank left (word++ .blank::List.replicate space .zero++List.replicate n .blank) base
    let start := Ssc.liftPos (Ssc.firstLabel q) (Ssc.liftPos (Ssc.firstLabel 1) raw)
    let code := Ssc.sequenceTM Ssc.frameMachine M
    let prepared := ((⟨0,Ssc.frameTape word left space⟩ : Ssc.Cfg q),origin)
    ∃ t finish, Ssc.Segment code base hi start (time+t) (Ssc.liftPos (Ssc.secondLabel 37) finish) ∧
      Turing.TM0.step code (Ssc.liftPos (Ssc.secondLabel 37) finish).1=none ∧
      Ssc.outputAt (Ssc.liftPos (Ssc.secondLabel 37) finish).1 (Ssc.D1.record I (entry v args)) ∧
      (t:ℝ)≤(N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      ∀ addr : ℤ, addr < base+n+1 → Ssc.cell finish addr=Ssc.cell prepared addr := by
  let word := Ssc.D1.query I v args
  let n := word.length
  let N := I.s+(Ssc.D1.encode I).length+2
  let space := N^b
  let bits := I.ell*I.prec
  let origin := base+n+1+space
  let oldHi := base+2*(n:ℤ)+space+1
  let newHi := ((space:ℤ)+bits)+origin
  let hi := max oldHi newHi
  let start : Ssc.Cfg q × ℤ := (⟨0,Ssc.frameTape word left space⟩,origin)
  have fmt := ssc_d1_query_format I v args positive
  have stop : word.headD .blank ≠ Ssc.Symbol.zero := fmt.2 ▸ (by decide : Ssc.Symbol.one ≠ .zero)
  obtain ⟨copied,halted⟩ := ssc_tm_prepare_frame word left space base fmt.1 stop
  have matching := ssc_tm_frame_agreement word left space ((space:ℤ)+bits) origin q
  obtain ⟨t,finish,call,halt,out,bound,safe⟩ := ssc_d1_vertex_subroutine M A b I entry ev v args arity origin start matching
  have lo : base≤ -(space:ℤ)+origin := by dsimp [origin]; omega
  have call' := FramedVertexProof.widen call lo (le_max_right oldHi newHi)
  have copied' := FramedVertexProof.widen copied (le_refl base) (le_max_left oldHi newHi)
  obtain ⟨ran,term⟩ := ssc_tm_sequence Ssc.frameMachine M copied' halted call'
  refine ⟨t,finish,?_,term halt,out,bound,?_⟩
  · convert ran using 1 <;> dsimp only [N,n,space,word] <;> omega
  · intro addr before
    change addr < base+(n:ℤ)+1 at before
    apply safe addr
    left
    change addr < -(space:ℤ)+origin
    dsimp only [origin]
    omega
