-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.pure_function_native_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:52.598951+00:00
-- url     : https://prove2.me/submissions/d20ad830-9f54-46a5-88f3-deb8a9843c98

import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Theorems.hex_b6.hex_92.Thm_StudentTeacher976_Adaptivity_oracle_protocol_machine

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.PureFunctionCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

def cpu (f : Word → Word) (w : Word) : Word :=
  if (w.drop 1).headD false then (frames (w.drop 3)).tail.headD []
  else OracleDriver.record true false [] (f (w.drop 2))

theorem frames_two (q s : Word) : frames (frame q ++ frame s)=[q,s] := by
  rw [frames_frame_append]
  have hs := frames_frame_append s []
  simp only [List.append_nil,frames_nil] at hs
  rw [hs]

theorem initial (f : Word → Word) (x : Word) :
    cpu f (OracleDriver.shifted x)=OracleDriver.record true false [] (f x) := by
  simp [cpu,OracleDriver.shifted]

theorem final (f : Word → Word) (answer : Bool) (q out : Word) :
    cpu f (OracleDriver.finalRecord answer q out)=out := by
  simp [cpu,OracleDriver.finalRecord,frames_two]

theorem poly (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    ComputableTidilyInPolyTime (cpu f) encBits encBits := by
  have hframes := computableInDegree_frames.computableInPolyTime.tidy
  have hframe : ComputableTidilyInPolyTime frame encBits encBits :=
    ComputableTidilyInPolyTime.of_linear
      (ComputableTidilyInLinearTimeAndSpace.of_frame (fun _ => rfl))
  have hparse : ComputableTidilyInPolyTime
      (fun w : Word => (frames (w.drop 3)).tail.headD []) encBits encBits := by
    fun_prop
  have hresponse : ComputableTidilyInPolyTime
      (fun w : Word => OracleDriver.record true false [] (f (w.drop 2))) encBits encBits := by
    unfold OracleDriver.record
    fun_prop
  unfold cpu
  fun_prop

theorem trace (f : Word → Word) (b : Polynomial ℕ)
    (hb : ∀ x : Word,(f x).length≤b.eval x.length) (O : Oracle) (x : Word) :
    OracleDriver.Trace (cpu f) O ((2*b+Polynomial.X+10).eval x.length)
      (OracleDriver.shifted x) (f x) 0 := by
  apply OracleDriver.Trace.done (OracleDriver.shifted x) false [] (f x) (f x)
  · simp only [OracleDriver.shifted,List.length_cons,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    omega
  · have h := hb x
    simp only [OracleDriver.record,List.length_cons,List.length_append,length_frame,
      List.length_nil,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  · exact initial f x
  · exact final f false [] (f x)

end StudentTeacher976.Adaptivity.PureFunctionCPU
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem solution (f : Word → Word)
    (hf : ComputableInPolyTime f encBits encBits) :
    ∃ M : OTM, ∀ O : Oracle, ∃ p : Polynomial ℕ, ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  have ht := hf.tidy
  obtain ⟨b,hb⟩ := ht.polyBounded_length.exists_polynomial
  have hb' : ∀ x : Word,(f x).length≤b.eval x.length := by
    intro x
    simpa only [encBits_apply] using hb x
  obtain ⟨M,hM⟩ := oracle_protocol_machine (PureFunctionCPU.cpu f)
    (PureFunctionCPU.poly f ht).computableInPolyTime
  refine ⟨M,?_⟩
  intro O
  obtain ⟨p,hp⟩ := hM O f 0 (2*b+Polynomial.X+10) (by
    intro x
    exact ⟨0,by simp,PureFunctionCPU.trace f b hb' O x⟩)
  exact ⟨p,by simpa only [List.headD_eq_head?_getD] using hp⟩
end
