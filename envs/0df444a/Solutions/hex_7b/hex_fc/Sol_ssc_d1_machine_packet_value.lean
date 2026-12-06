-- Prove2me | solution 1 for ssc_d1_machine_packet_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:03.351931+00:00
-- url     : https://prove2.me/submissions/d781a294-4077-4675-a843-b44a57bf0157

import Definitions.hex_6e.hex_46.Def_SscPacketValue
import Theorems.hex_c2.hex_81.Thm_ssc_d1_machine_packet_sources
import Theorems.hex_7e.hex_1c.Thm_ssc_d1_machine_packet_coefficient

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram Ssc.D1.PacketTerm Ssc.D1.PacketCallback
open OAI.Algorithms.SubexponentialSAT

private theorem finalWord {v w m A R} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A) (one : A)
    (valid : Implements K params ops c.write) (fixed : ∀x,(c.write x).length=w) (read : A→R) (alg : ops.Correct read)
    (unit : read one=1) (inj : Function.Injective read) (bits rest : List Bool) (T : PacketTable A m) (dw : ℕ) (s : Store (Scope v))
    (h : PacketCounter.Header (w:=w) K params ops c one bits (PacketStart.suffix c T rest) T.rows T.target.get dw s)
    (pos : s (bank v (pub v 0))=PacketStart.suffix c T rest)
    (coeff : s (bank v (aux v 18))=c.write (ops.coefficient one (T.rows.map (ops.readRow one bits)) T.target)) :
    let out := (PacketStart.finish K).proc.result s
    SourceMachine.Frame (w:=w) K params ops c bits (out ∘ PacketStart.lane v) ∧ out (bank v (pub v 0))=rest ∧
    out (bank v (pub v 20))=c.write (ops.packetAt one T bits) := by
  let a := (assign (bank v (pub v 20)) (PacketStart.side v 18)).proc.result s
  let t := (PacketStart.finish K).proc.result s
  have keep (j : Fin (v+32)) (ne : j≠publicPort v 20) : a (PacketStart.lane v j)=s (PacketStart.lane v j) :=
    Function.update_of_ne ((bank v).injective.ne ((core v).injective.ne ne)) ..
  have env : SourceMachine.Frame (w:=w) K params ops c bits (a ∘ PacketStart.lane v) :=
    ⟨fun j hj=>(keep _ (ip j 20)).trans (h.frame.config j hj),(keep _ ((publicPort v).injective.ne (by decide : (1:Reg)≠20))).trans h.frame.args,
      (congrArg List.length (keep _ ((publicPort v).injective.ne (by decide : (2:Reg)≠20)))).trans h.frame.width,
      (keep _ ((publicPort v).injective.ne (by decide : (3:Reg)≠20))).trans h.frame.zero⟩
  let x := ops.coefficient one (T.rows.map (ops.readRow one bits)) T.target
  have y : a (bank v (pub v 20))=c.write x := (copyValue (bank v (pub v 20)) (PacketStart.side v 18) s).trans coeff
  have raw : (a ∘ PacketStart.lane v) (publicPort v 0)=PacketStart.suffix c T rest :=
    (keep _ ((publicPort v).injective.ne (by decide : (0:Reg)≠20))).trans pos
  obtain ⟨fr,cursor,value⟩ := ssc_d1_machine_packet_sources K params ops c one valid fixed read alg unit inj bits rest T.sources x
    (a ∘ PacketStart.lane v) env raw y
  have projected_ : t ∘ PacketStart.lane v=(SourceMachine.program K).proc.result (a ∘ PacketStart.lane v) := projected _ _ _
  exact ⟨projected_ ▸ fr,(congrFun projected_ (publicPort v 0)).trans cursor,(congrFun projected_ (publicPort v 20)).trans value⟩

/-- A fixed machine evaluates a complete serialized packet at its creation precision.
It returns the next record cursor and the encoded value. The exponential choice count
multiplies time only, including the parsing, counter initialization and source product. -/
theorem solution {v : ℕ} (K : Kernel v) : ∃ D : ℕ,
    ∀ {w m : ℕ} {A R : Type} [CommRing R] (params : Store v) (ops : RingCode A) (c : TapeCodec A) (one : A)
    (valid : Implements K params ops c.write) (fixed : ∀x,(c.write x).length=w)
    (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest : List Bool) (T : PacketTable A m) (s : Store (Scope v)) (B : ℕ),
    2≤B → Fits s B → PacketTerm.Frame (w:=w) (m:=m) K params ops c one bits (s ∘ bank v) →
    s (bank v (pub v 0))=(TapeCodec.packet c m).write T++rest →
    ∃ (steps : ℕ) (out : Store (Scope v)),
      steps≤B^D*2^(choiceBits T.rows.length m) ∧
      (PacketValue.routine K).Returns (B^D) (ListRegisterProgram.wordStore s) steps (ListRegisterProgram.wordStore out) ∧
      SourceMachine.Frame (w:=w) K params ops c bits (out ∘ PacketStart.lane v) ∧ out (bank v (pub v 0))=rest ∧
      out (bank v (pub v 20))=c.write (ops.packetAt one T bits) := by
  obtain ⟨a,before⟩ := Bracket.measure _ (PacketStart.setupPoly v)
  obtain ⟨f,after_⟩ := Bracket.measure _ (PacketStart.finishPoly K)
  obtain ⟨d,e,evaluate⟩ := ssc_d1_machine_packet_coefficient K
  obtain ⟨D,envelope⟩ := Bracket.exponent (Scope v) a d e f
  refine ⟨D,?_⟩
  intro w m A R _inst params ops c one valid fixed read alg unit inj bits rest T s B enough fit frame source
  let init := (PacketStart.setup v).proc.result s
  let H := Bracket.firstRoom B a
  let dw := Nat.clog 2 (m+1)
  let W := choiceBits T.rows.length m
  have limits := before B s enough fit
  have large : 2≤H := by dsimp [H,Bracket.firstRoom]; omega
  have ok : Fits init H := fits_mono limits.2 (by dsimp [H,Bracket.firstRoom]; omega)
  obtain ⟨header,zeros,initial⟩ := PacketStart.fields K params ops c one bits rest T s frame source
  have word : init (fixedPort v 3)=List.replicate W false := zeros
  obtain ⟨t,z,time_,mid,post,cursor,result⟩ := evaluate params ops c one valid fixed read alg unit inj
    bits (PacketStart.suffix c T rest) T.rows T.target dw H init (Nat.le_pow_clog (by decide : 1<2) _) large ok header
    (by rw [word,List.length_replicate]; rfl) (by rw [word,WordCounter.zeroValue]) initial
  have middle := widen (PacketCounter.evaluator K) mid (PacketValue.room (Scope v) H d e)
  obtain ⟨u,ht,run⟩ := Bracket.run (a:=a) (d:=d) (e:=e) (f:=f) (W:=W) (PacketStart.setup v) (PacketCounter.evaluator K)
    (PacketStart.finish K) s z enough fit limits.1 (fun u b hb hu=>(after_ b u hb hu).1) time_ middle
  have pol := envelope B enough
  obtain ⟨finalFrame,remaining,ans⟩ := finalWord K params ops c one valid fixed read alg unit inj bits rest T dw z post cursor result
  exact ⟨u,_,ht.trans (Nat.mul_le_mul_right _ pol),widen _ run pol,finalFrame,remaining,ans⟩
