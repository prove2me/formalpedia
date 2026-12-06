-- Prove2me | solution 1 for ssc_d1_track_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:24.306621+00:00
-- url     : https://prove2.me/submissions/7329f607-9502-42c6-bbad-150b48664433

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_0d.hex_47.Thm_ssc_tm_track_run
import Theorems.hex_fe.hex_70.Thm_ssc_tm_subroutine_call


theorem solution {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) (base : ℤ) (start : Ssc.Cfg (Ssc.trackStates q) × ℤ) :
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    Ssc.OnTrack base (-(space:ℤ)) ((space:ℤ)+bits) (Turing.TM0.init (Ssc.D1.query I v args),0) start →
      ∃ n finish, Ssc.Segment (Ssc.trackMachine M) (base-2*space) (base+2*((space:ℤ)+bits)) start n finish ∧
        Turing.TM0.step (Ssc.trackMachine M) finish.1=none ∧
        Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
        (n:ℝ)≤2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
        ∀ j : ℤ, Ssc.cell finish (base+2*j+1)=Ssc.cell start (base+2*j+1) := by
  let N := I.s+(Ssc.D1.encode I).length+2
  let S := N^b
  let len := I.ell*I.prec
  let word := Ssc.D1.query I v args
  let src : Ssc.Cfg q × ℤ := (Turing.TM0.init word,0)
  let out := Ssc.D1.record I (entry v args)
  have lengthOut : out.length=len := by simp [out,len,Ssc.D1.record,List.length_flatMap,List.sum_replicate]
  dsimp only
  intro prepared
  obtain ⟨t,exec,time⟩ := evaluation v args arity
  have same : Ssc.SameInterval 0 (-(S:ℤ)) ((S:ℤ)+len) src src :=
    ⟨rfl,by simp,fun j _ _ => by simp⟩
  obtain ⟨endSrc,bits,run,halt,answer,ident,ends,_⟩ := ssc_tm_subroutine_call M word (·=out) t S len exec
    (fun _ eq => eq ▸ lengthOut.le) 0 src same
  subst bits
  simp only [add_zero] at run ends
  obtain ⟨n,finish,_,limit,physical,rel,stops,untouched⟩ := ssc_tm_track_run M run start prepared
  have align (i : ℕ) (le : i≤out.length) : finish.1.Tape.nth (2*(i:ℤ))=endSrc.1.Tape.nth (i:ℤ) := by
    have q := rel.2.2 (endSrc.2+i) (by omega) (by omega)
    change finish.1.Tape.nth (base+2*(endSrc.2+(i:ℤ))-finish.2)=endSrc.1.Tape.nth (endSrc.2+(i:ℤ)-endSrc.2) at q
    simpa only [rel.2.1,show base+2*(endSrc.2+(i:ℤ))-(base+2*endSrc.2)=2*(i:ℤ) by ring,
      show endSrc.2+(i:ℤ)-endSrc.2=(i:ℤ) by ring] using q
  refine ⟨n,finish,?_,stops halt,⟨fun i => (align i.val i.isLt.le).trans (answer.1 i),
    (align out.length le_rfl).trans answer.2⟩,?_,untouched⟩
  · convert physical using 1 <;> dsimp only [N,S,len] <;> ring
  · have nle : (n:ℝ)≤2*(t:ℝ) := by exact_mod_cast limit
    exact nle.trans (mul_le_mul_of_nonneg_left time (by norm_num))
