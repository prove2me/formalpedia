-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.sweepPrinter_meter_static_width
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:24:43.94279+00:00
-- url     : https://prove2.me/submissions/4b869275-ddef-44ae-8054-d631de3c660b

import Theorems.hex_b6.hex_a6.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_Local_prepareBlock_measured
import Theorems.hex_4e.hex_56.Thm_OAI_Computability_BorderVNP_StackProcedure_listFlatten_degree
import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Theorems.hex_b8.hex_6f.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_blockMultiplicity
import Theorems.hex_44.hex_ea.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_getBlocks
import Theorems.hex_87.hex_eb.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_sumBinary
import Theorems.hex_e0.hex_93.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_takeWeights
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming add → dc0
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming c → dc1
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming comp → dc2
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming mul → dc3
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming x → dc5
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming boolCode → dc7
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming bound → dc8
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming choose → dc10
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming chooseBit → dc11
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming comp → dc12
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming constant → dc13
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming duplicate → dc14
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming first → dc15
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming identity → dc17
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming inplace → dc18
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming iterate → dc19
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming left → dc20
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming length → dc21
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listEmpty → dc24
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listHead → dc25
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listScanP → dc29
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listTail → dc30
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listUncons → dc31
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming pair → dc32
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming parallel → dc33
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming second → dc35
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming shared → dc36
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming swap → dc38
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming unprefix → dc41
open OAI.ExactQuantumFactoring.BitStackProgram renaming emptyCode → dc42
open OAI.ExactQuantumFactoring.BitStackProgram renaming listCode → dc43
open OAI.ExactQuantumFactoring.BitStackProgram renaming listScan → dc44
open OAI.ExactQuantumFactoring.BitStackProgram renaming listView → dc45
open OAI.ExactQuantumFactoring.BitStackProgram renaming prodCode → dc46
open OAI.ExactQuantumFactoring.BitStackProgram renaming unaryCode → dc48
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
-- OAI.Computability.BorderVNP.CellEmitWordCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFListFlattenCost
section

set_option maxHeartbeats 6000000
namespace OAI
namespace Computability
namespace BorderVNP
set_option maxRecDepth 40000
namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- The installed word join has a quadratic clock in its list-coded input. -/
theorem listJoinWords_degree : listJoinWords.bound.natDegree ≤ 2 := by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring));
            let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring)))); let zc := (@_root_.List.{0} Bool); let zd := (@_root_.List.{0} (@zc)); let ze := (@dc8 (@zd)); let zf := (@_root_.Prod.{0, 0} (@zd)); let zg := (@zf (@zc));
            let zh := (@_root_.id.{1} (@zc)); let zi := (@dc43 (@zc) (@zh)); let zj := (@dc46 (@zd)); let zk := (@zj (@zc) (@zi) (@zh)); let zl := (@_root_.Prod.mk.{0, 0} (@zd)); let zm := (@zl (@zc)); let zn := (@_root_.id.{1} (@zd)); let zo := (@_root_.List.nil.{0} Bool); let zp := (@(fun (_pt_v2 : (@zd)) => (@zo)));
            let zq := (@dc17 (@zd) (@zi)); let zr := (@dc13 (@zd) (@zc) (@zi) (@zh) (@zo)); let zs := (@ze (@zg) (@zi) (@zk) ((@(fun («a» : (@zd)) => (@zm (@zn (@«a»)) (@zo)))) :) (@dc32 (@zd) (@zd) (@zc) (@zi) (@zi) (@zh) (@zn) ((@zp) :) (@zq) (@zr)));
            let zt := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zu := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring));
            let zv := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring)));
            let zw := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zu) (@zv)) Nat ((@(fun (_pt_v3 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zu) (@zv)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zx := (@_root_.OfNat.ofNat.{0} Nat);
            let zy := (@zx (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4))); let zz := (@zw (@zy)); let zA := (@zt (@zz)); let zB := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zC := (@zb (@zB)); let zD := (@zC (@zs)); let zE := (@zA (@zD)); let zF := (@zx (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2)));
            let zG := (@zw (@zF)); let zH := (@zb (@zE) (@zG)); let zI := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zJ := (@dc8 (@zg)); let zK := (@zJ (@zc) (@zk) (@zh)); let zL := (@_root_.Prod.{0, 0} (@zc)); let zM := (@zL (@zc)); let zN := (@_root_.Prod.fst.{0, 0} (@zc)); let zO := (@_root_.Prod.snd.{0, 0} (@zc));
            let zP := (@(fun (_pt_v7 : (@zM)) => (@_root_.HAppend.hAppend.{0, 0, 0} (@zc) (@zc) (@zc) (@_root_.instHAppendOfAppend.{0} (@zc) (@_root_.List.instAppend.{0} Bool)) (@zN (@zc) (@_pt_v7)) (@zO (@zc) (@_pt_v7))))); let zQ := (@_root_.Prod.swap.{0, 0} (@zc)); let zR := (@zQ (@zc));
            let zS := (@_root_.Function.comp.{1, 1, 1} (@zM) (@zM) (@zc) ((@zP) :) (@zR)); let zT := (@_root_.Prod.mk.{0, 0} (@zc)); let zU := (@zT (@zc)); let zV := (@_root_.Prod.snd.{0, 0} (@zd)); let zW := (@zV (@zc)); let zX := (@_root_.Prod.fst.{0, 0} (@zd)); let zY := (@zX (@zc)); let zZ := (@dc46 (@zc));
            let zba := (@zZ (@zc) (@zh) (@zh)); let zbb := (@dc38 (@zc)); let zbc := (@zbb (@zc) (@zh) (@zh)); let zbd := (@dc12 (@zM) (@zM) (@zc) (@zba) (@zba) (@zh) (@zR) ((@zP) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.append) (@zbc));
            let zbe := (@zK ((@(fun («x» : (@zg)) => (@_root_.List.foldl.{0, 0} (@zc) (@zc) ((@(fun («b» : (@zc)) => (@(fun (_pt_v6 : (@zc)) => (@zS (@zU (@_pt_v6) (@«b»))))))) :) (@zW (@«x»)) (@zY (@«x»))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList (@zc) (@zc) (@zh) (@zh) (@zS) (@zo) (@zbd) (@zB) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listJoinWords._proof_2)));
            let zbf := (@zx (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zbg := (@zf (@zd)); let zbh := (@zj (@zd) (@zi) (@zi)); let zbi := (@zl (@zd)); let zbj := (@ze (@zbg) (@zi) (@zbh) ((@(fun (_pt_v8 : (@zd)) => (@zbi (@_pt_v8) (@_pt_v8)))) :) (@dc14 (@zd) (@zi))); let zbk := (@zC (@zbj)); let zbl := (@zA (@zbk));
            let zbm := (@zb (@zbl) (@zG)); let zbn := (@dc8 (@zbg)); let zbo := (@zX (@zd)); let zbp := (@zV (@zd)); let zbq := (@zbn (@zg) (@zbh) (@zk) ((@(fun (_pt_v9 : (@zbg)) => (@zm (@zn (@zbo (@_pt_v9))) (@zp (@zbp (@_pt_v9)))))) :) (@dc33 (@zd) (@zd) (@zd) (@zi) (@zi) (@zi) (@zn) (@zc) (@zh) ((@zp) :) (@zq) (@zr)));
            let zbr := (@zx (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zbs := (@zw (@zbr)); let zbt := (@zt (@zbs) (@zB)); let zbu := (@dc0 (@zbt)); let zbv := (@zx (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbw := (@zw (@zbv)); let zbx := (@zx (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0)));
            let zby := (@dc3 (@zbs) (@zB) (@zbx) (@zbf) (@dc1 (@zbr)) (@dc5)); let zbz := (@dc1 (@zbv)); let zbA := (@zbu (@zbw) (@zbf) (@zbx) (@zby) (@zbz)); let zbB := (@dc3 (@zz)); let zbC := (@dc1 (@zy)); let zbD := (@dc0 (@zB)); let zbE := (@zbD (@zbj) (@zbf) (@zbf) (@dc5) (@zbA)); let zbF := (@dc1 (@zF)); let zbG := (@zL (@zd));
            let zbH := (@zZ (@zd) (@zh) (@zi)); let zbI := (@zbn (@zbG) (@zbh) (@zbH)); let zbJ := (@_root_.Function.comp.{1, 1, 1} (@zbg) (@zbg)); let zbK := (@zT (@zd)); let zbL := (@(fun (_pt_v10 : (@zbg)) => (@zbK (@zp (@zbo (@_pt_v10))) (@zbp (@_pt_v10))))); let zbM := (@_root_.Prod.swap.{0, 0} (@zd)); let zbN := (@zbM (@zd));
            let zbO := (@(fun (_pt_v11 : (@zbg)) => (@zbi (@zn (@zbo (@_pt_v11))) (@zbp (@_pt_v11))))); let zbP := (@zbJ (@zbg) (@zbN) ((@zbO) :)); let zbQ := (@dc12 (@zbg) (@zbg)); let zbR := (@dc20 (@zd)); let zbS := (@zbR (@zc) (@zd) (@zi) (@zh) ((@zp) :) (@zr) (@zi)); let zbT := (@dc38 (@zd)); let zbU := (@zbT (@zd) (@zi) (@zi));
            let zbV := (@zbR (@zd) (@zd) (@zi) (@zi) (@zn) (@zq) (@zi)); let zbW := (@zbQ (@zbg) (@zbh) (@zbh) (@zbh) ((@zbO) :) (@zbN) (@zbU) (@zbV)); let zbX := (@zbI (@zbJ (@zbG) ((@zbL) :) (@zbP)) (@zbQ (@zbG) (@zbh) (@zbh) (@zbH) (@zbP) ((@zbL) :) (@zbS) (@zbW))); let zbY := (@zC (@zbX)); let zbZ := (@zA (@zbY));
            let zca := (@zb (@zbZ) (@zG)); let zcb := (@dc8 (@zbG)); let zcc := (@zcb (@zg) (@zbH) (@zk) (@zQ (@zd)) (@zbb (@zd) (@zh) (@zi))); let zcd := (@zI (@zcc)); let zce := (@zbn (@zbg) (@zbh) (@zbh)); let zcf := (@zce (@zbP) (@zbW)); let zcg := (@zC (@zcf)); let zch := (@zA (@zcg)); let zci := (@zb (@zch) (@zG));
            let zcj := (@zbI ((@zbL) :) (@zbS)); let zck := (@zce ((@zbO) :) (@zbV)); let zcl := (@zC (@zck)); let zcm := (@zA (@zcl)); let zcn := (@zb (@zcm) (@zG)); let zco := (@zce (@zbN) (@zbU)); let zcp := (@zb (@zbt)); let zcq := (@zt (@zbw)); let zcr := (@ze (@zd) (@zi) (@zi)); let zcs := (@zcr (@zn) (@zq)); let zct := (@zcq (@zcs));
            let zcu := (@zx (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zcv := (@zw (@zcu)); let zcw := (@dc3 (@zbw)); let zcx := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1)); let zcy := (@dc1 (@zcu));
            let zcz := (@dc0 (@zcp (@zct)) (@zcv) (@zbf) (@zbx) (@zbu (@zct) (@zbf) (@zbx) (@zby) (@zcw (@zcs) (@zbx) (@zbx) (@zbz) (@zcx))) (@zcy)); let zcA := (@zbD (@zck) (@zbf) (@zbf) (@dc5) (@zcz)); let zcB := (@zx (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zcC := (@zw (@zcB)); let zcD := (@dc0 (@zt (@zcC) (@zB)));
            let zcE := (@dc1 (@zcB)); let zcF := (@dc3 (@zcC) (@zB) (@zbx) (@zbf) (@zcE) (@dc5)); let zcG := (@zcD (@zcv) (@zbf) (@zbx) (@zcF) (@zcy));
            let zcH := (@dc0 (@zb (@zck) (@zcn)) (@zI (@zco) (@zcl)) (@zbf) (@zbf) (@dc0 (@zck) (@zcn) (@zbf) (@zbf) (@zcz) (@dc0 (@zcm) (@zG) (@zbf) (@zbx) (@zbB (@zcl) (@zbx) (@zbf) (@zbC) (@zcA)) (@zbF))) (@dc2 (@zco) (@zcl) (@zbf) (@zbf) (@zcG) (@zcA))); let zcI := (@zbD (@zcf) (@zbf) (@zbf) (@dc5) (@zcH));
            let zcJ := (@ze (@zc) (@zi) (@zh)); let zcK := (@zcJ ((@zp) :) (@zr)); let zcL := (@zcq (@zcK)); let zcM := (@zt (@zG) (@zB)); let zcN := (@dc0 (@zcM)); let zcO := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat))); let zcP := (@_root_.List.length.{0} Bool);
            let zcQ := (@zcO (@zcP (@zh (@zo))) (@zF)); let zcR := (@dc3 (@zG) (@zB) (@zbx) (@zbf) (@zbF) (@dc5)); let zcS := (@zcN (@zw (@zcQ)) (@zbf) (@zbx) (@zcR) (@dc1 (@zcQ)));
            let zcT := (@dc0 (@zb (@zcf) (@zci)) (@zI (@zcj) (@zcg)) (@zbf) (@zbf) (@dc0 (@zcf) (@zci) (@zbf) (@zbf) (@zcH) (@dc0 (@zch) (@zG) (@zbf) (@zbx) (@zbB (@zcg) (@zbx) (@zbf) (@zbC) (@zcI)) (@zbF))) (@dc2 (@zcj) (@zcg) (@zbf) (@zbf) (@dc0 (@zcp (@zcL)) (@zcv) (@zbf) (@zbx) (@zbu (@zcL) (@zbf) (@zbf) (@zby) (@zcw (@zcK) (@zbx) (@zbf) (@zbz) (@zcS))) (@zcy)) (@zcI)));
            let zcU := (@zbD (@zbX) (@zbf) (@zbf) (@dc5) (@zcT)); let zcV := (@dc2 (@zcc));
            let zcW := (@dc0 (@zb (@zbj) (@zbm)) (@zI (@zbq) (@zbk)) (@zbf) (@zbf) (@dc0 (@zbj) (@zbm) (@zbf) (@zbf) (@zbA) (@dc0 (@zbl) (@zG) (@zbf) (@zbx) (@zbB (@zbk) (@zbx) (@zbf) (@zbC) (@zbE)) (@zbF))) (@dc2 (@zbq) (@zbk) (@zbf) (@zbf) (@dc0 (@zb (@zbX) (@zca)) (@zcd (@zbY)) (@zbf) (@zbf) (@dc0 (@zbX) (@zca) (@zbf) (@zbf) (@zcT) (@dc0 (@zbZ) (@zG) (@zbf) (@zbx) (@zbB (@zbY) (@zbx) (@zbf) (@zbC) (@zcU)) (@zbF))) (@zcV (@zbY) (@zbf) (@zbf) (@zcG) (@zcU))) (@zbE)));
            let zcX := (@zbD (@zs) (@zbf) (@zbf) (@dc5) (@zcW)); let zcY := (@zJ (@zg)); let zcZ := (@zcY (@zk) (@zk)); let zda := (@_root_.Function.comp.{1, 1, 1} (@zg)); let zdb := (@_root_.Prod.{0, 0} Nat (@zg)); let zdc := (@dc44 (@zc) (@zc) (@zS));
            let zdd := (@(fun (_pt_v12 : (@zdb)) => (@_root_.Nat.iterate.{1} (@zg) (@zdc) (@_root_.Prod.fst.{0, 0} Nat (@zg) (@_pt_v12)) (@_root_.Prod.snd.{0, 0} Nat (@zg) (@_pt_v12))))); let zde := (@_root_.Prod.mk.{0, 0} Nat (@zg)); let zdf := (@zda (@zd)); let zdg := (@(fun (_pt_v14 : (@zd)) => (@zcP (@zi (@_pt_v14)))));
            let zdh := (@zdf Nat ((@zdg) :) (@zY)); let zdi := (@_root_.id.{1} (@zg)); let zdj := (@(fun (_pt_v13 : (@zg)) => (@zde (@zdh (@_pt_v13)) (@zdi (@_pt_v13))))); let zdk := (@dc12 (@zg)); let zdl := (@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») Bool.true))); let zdm := (@dc46 Nat (@zg) ((@zdl) :) (@zk));
            let zdn := (@dc29 (@zc) (@zc) (@zh) (@zh) (@zS) (@zo) (@zbd)); let zdo := (@_root_.OfNat.ofNat.{0} (@za) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@za) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zdp := (@zb (@zcM) (@zdo)); let zdq := (@zb (@zdp) (@zB));
            let zdr := (@dc19 (@zg) (@zk) (@zdc) (@zdn) (@zdq) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList._proof_3 (@zc) (@zc) (@zh) (@zh) (@zS) (@zB) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listJoinWords._proof_2))); let zds := (@dc32 (@zg)); let zdt := (@zdk (@zd));
            let zdu := (@(fun (_pt_v16 : (@zd)) => (@zh (@zi (@_pt_v16))))); let zdv := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.precompose (@zc) Nat (@zd) (@zh) ((@zdl) :) (@zcP) (@dc21) (@zi)); let zdw := (@dc15 (@zd) (@zc) (@zi) (@zh)); let zdx := (@zdt Nat (@zk) ((@zdu) :) ((@zdl) :) (@zY) ((@zdg) :) (@zdv) (@zdw));
            let zdy := (@dc17 (@zg) (@zk)); let zdz := (@zds Nat (@zg) (@zk) ((@zdl) :) (@zk) (@zdh) (@zdi) (@zdx) (@zdy)); let zdA := (@zcZ (@zda (@zdb) (@zg) ((@zdd) :) ((@zdj) :)) (@zdk (@zdb) (@zg) (@zk) (@zdm) (@zk) ((@zdj) :) ((@zdd) :) (@zdr) (@zdz))); let zdB := (@zC (@zdA)); let zdC := (@zA (@zdB)); let zdD := (@zb (@zdC) (@zG));
            let zdE := (@dc35 (@zd) (@zc) (@zi) (@zh)); let zdF := (@zK (@zW) (@zdE)); let zdG := (@zJ (@zdb) (@zk) (@zdm) ((@zdj) :) (@zdz)); let zdH := (@zC (@zdG)); let zdI := (@zA (@zdH)); let zdJ := (@zb (@zdI) (@zG)); let zdK := (@dc8 (@zdb)); let zdL := (@zdK (@zg) (@zdm) (@zk) ((@zdd) :) (@zdr));
            let zdM := (@_root_.Prod.{0, 0} (@zg)); let zdN := (@zdM (@zg)); let zdO := (@dc46 (@zg)); let zdP := (@zdO (@zg) (@zk) (@zk)); let zdQ := (@_root_.Prod.mk.{0, 0} (@zg)); let zdR := (@zJ (@zdN) (@zk) (@zdP) ((@(fun (_pt_v17 : (@zg)) => (@zdQ (@zg) (@_pt_v17) (@_pt_v17)))) :) (@dc14 (@zg) (@zk))); let zdS := (@zC (@zdR));
            let zdT := (@zA (@zdS)); let zdU := (@zb (@zdT) (@zG)); let zdV := (@dc0 (@zb (@zdR) (@zdU))); let zdW := (@dc8 (@zdN)); let zdX := (@zdW (@zdb) (@zdP) (@zdm)); let zdY := (@_root_.Prod.fst.{0, 0} (@zg)); let zdZ := (@zdY (@zg)); let zea := (@_root_.Prod.snd.{0, 0} (@zg)); let zeb := (@zea (@zg)); let zec := (@dc33 (@zg));
            let zed := (@zdX ((@(fun (_pt_v18 : (@zdN)) => (@zde (@zdh (@zdZ (@_pt_v18))) (@zdi (@zeb (@_pt_v18)))))) :) (@zec Nat (@zg) (@zk) ((@zdl) :) (@zk) (@zdh) (@zg) (@zk) (@zdi) (@zdx) (@zdy))); let zee := (@zbD (@zdR) (@zbf) (@zbf) (@dc5) (@zbA));
            let zef := (@dc0 (@zdR) (@zdU) (@zbf) (@zbf) (@zbA) (@dc0 (@zdT) (@zG) (@zbf) (@zbx) (@zbB (@zdS) (@zbx) (@zbf) (@zbC) (@zee)) (@zbF))); let zeg := (@zdM Nat); let zeh := (@zdO Nat (@zk) ((@zdl) :)); let zei := (@zdW (@zeg) (@zdP) (@zeh)); let zej := (@_root_.Function.comp.{1, 1, 1} (@zdN));
            let zek := (@(fun (_pt_v19 : (@zeg)) => (@zdQ Nat (@zdi (@zdY Nat (@_pt_v19))) (@zea Nat (@_pt_v19))))); let zel := (@_root_.Prod.swap.{0, 0} Nat (@zg)); let zem := (@(fun (_pt_v20 : (@zdN)) => (@zde (@zdh (@zdZ (@_pt_v20))) (@zeb (@_pt_v20))))); let zen := (@zej (@zdb) (@zeg) (@zel) ((@zem) :)); let zeo := (@dc12 (@zdN));
            let zep := (@dc20 (@zg)); let zeq := (@zep (@zg)); let zer := (@zeq Nat (@zk) (@zk) (@zdi) (@zdy) ((@zdl) :)); let zes := (@dc38 Nat (@zg) ((@zdl) :) (@zk)); let zet := (@zep Nat (@zg) (@zk) ((@zdl) :) (@zdh) (@zdx) (@zk)); let zeu := (@zeo (@zdb) (@zeg) (@zdP) (@zdm) (@zeh) ((@zem) :) (@zel) (@zes) (@zet));
            let zev := (@zei (@zej (@zeg) (@zeg) ((@zek) :) (@zen)) (@zeo (@zeg) (@zeg) (@zdP) (@zeh) (@zeh) (@zen) ((@zek) :) (@zer) (@zeu))); let zew := (@zC (@zev)); let zex := (@zA (@zew)); let zey := (@zb (@zex) (@zG)); let zez := (@dc8 (@zeg)); let zeA := (@_root_.Prod.swap.{0, 0} (@zg)); let zeB := (@dc38 (@zg));
            let zeC := (@zez (@zdb) (@zeh) (@zdm) (@zeA Nat) (@zeB Nat (@zk) ((@zdl) :))); let zeD := (@zei (@zen) (@zeu)); let zeE := (@zC (@zeD)); let zeF := (@zA (@zeE)); let zeG := (@zb (@zeF) (@zG)); let zeH := (@zez (@zeg) (@zeh) (@zeh) ((@zek) :) (@zer)); let zeI := (@zdX ((@zem) :) (@zet)); let zeJ := (@zC (@zeI));
            let zeK := (@zA (@zeJ)); let zeL := (@zb (@zeK) (@zG)); let zeM := (@zdK (@zeg) (@zdm) (@zeh) (@zel) (@zes)); let zeN := (@zJ Nat (@zk) ((@zdl) :) (@zdh) (@zdx)); let zeO := (@zcq (@zeN)); let zeP := (@zJ (@zd) (@zk)); let zeQ := (@zeP ((@zdu) :) (@zY) (@zdw)); let zeR := (@zC (@zeQ)); let zeS := (@zA (@zeR));
            let zeT := (@zb (@zeS) (@zG)); let zeU := (@ze Nat ((@zdu) :) ((@zdl) :) ((@zdg) :) (@zdv)); let zeV := (@zcD (@zcC) (@zbf) (@zbx) (@zcF) (@zcE)); let zeW := (@zbD (@zeQ) (@zbf) (@zbf) (@dc5) (@zeV)); let zeX := (@zcN (@zdo) (@zbf) (@zbx) (@zcR) (@zcx));
            let zeY := (@dc0 (@zcp (@zeO)) (@zcv) (@zbf) (@zbx) (@zbu (@zeO) (@zbf) (@zbf) (@zby) (@zcw (@zeN) (@zbx) (@zbf) (@zbz) (@dc0 (@zb (@zeQ) (@zeT)) (@zI (@zeU) (@zeR)) (@zbf) (@zbf) (@dc0 (@zeQ) (@zeT) (@zbf) (@zbf) (@zeV) (@dc0 (@zeS) (@zG) (@zbf) (@zbx) (@zbB (@zeR) (@zbx) (@zbf) (@zbC) (@zeW)) (@zbF))) (@dc2 (@zeU) (@zeR) (@zbf) (@zbf) (@zeX) (@zeW))))) (@zcy));
            let zeZ := (@zbD (@zeI) (@zbf) (@zbf) (@dc5) (@zeY)); let zfa := (@dc0 (@zb (@zeI) (@zeL)) (@zI (@zeM) (@zeJ)) (@zbf) (@zbf) (@dc0 (@zeI) (@zeL) (@zbf) (@zbf) (@zeY) (@dc0 (@zeK) (@zG) (@zbf) (@zbx) (@zbB (@zeJ) (@zbx) (@zbf) (@zbC) (@zeZ)) (@zbF))) (@dc2 (@zeM) (@zeJ) (@zbf) (@zbf) (@zcG) (@zeZ)));
            let zfb := (@zbD (@zeD) (@zbf) (@zbf) (@dc5) (@zfa)); let zfc := (@zcZ (@zdi) (@zdy)); let zfd := (@zcq (@zfc)); let zfe := (@dc0 (@zcp (@zfd)) (@zcv) (@zbf) (@zbx) (@zbu (@zfd) (@zbf) (@zbx) (@zby) (@zcw (@zfc) (@zbx) (@zbx) (@zbz) (@zcx))) (@zcy));
            let zff := (@dc0 (@zb (@zeD) (@zeG)) (@zI (@zeH) (@zeE)) (@zbf) (@zbf) (@dc0 (@zeD) (@zeG) (@zbf) (@zbf) (@zfa) (@dc0 (@zeF) (@zG) (@zbf) (@zbx) (@zbB (@zeE) (@zbx) (@zbf) (@zbC) (@zfb)) (@zbF))) (@dc2 (@zeH) (@zeE) (@zbf) (@zbf) (@zfe) (@zfb))); let zfg := (@zbD (@zev) (@zbf) (@zbf) (@dc5) (@zff));
            let zfh := (@zdV (@zI (@zed) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zed) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zev) (@zey)) (@zI (@zeC) (@zew)) (@zbf) (@zbf) (@dc0 (@zev) (@zey) (@zbf) (@zbf) (@zff) (@dc0 (@zex) (@zG) (@zbf) (@zbx) (@zbB (@zew) (@zbx) (@zbf) (@zbC) (@zfg)) (@zbF))) (@dc2 (@zeC) (@zew) (@zbf) (@zbf) (@zcG) (@zfg))) (@zee)));
            let zfi := (@zbD (@zdG) (@zbf) (@zbf) (@dc5) (@zfh)); let zfj := (@zt (@zcv) (@zB)); let zfk := (@zcZ (@zdc)); let zfl := (@zfk (@dc18 (@zg) (@zk) (@zdc) (@zdn))); let zfm := (@zI (@zfl) (@zdq)); let zfn := (@zb (@zfm) (@zdo)); let zfo := (@zt (@zB) (@zfn)); let zfp := (@zx (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9)));
            let zfq := (@dc0 (@zfj)); let zfr := (@dc3 (@zcv) (@zB) (@zbx) (@zbf) (@zcy) (@dc5)); let zfs := (@zcq (@zB)); let zft := (@zb (@zfs)); let zfu := (@zx (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let zfv := (@zw (@zfu)); let zfw := (@zt (@zfv)); let zfx := (@zfk (@zdn)); let zfy := (@zfw (@zfx)); let zfz := (@dc0 (@zfs));
            let zfA := (@zcw (@zB) (@zbx) (@zbf) (@zbz) (@dc5)); let zfB := (@dc3 (@zfv)); let zfC := (@dc1 (@zfu)); let zfD := (@_root_.Prod.{0, 0} Bool (@zg)); let zfE := (@dc46 Bool (@zg) (@dc7) (@zk)); let zfF := (@_root_.Prod.mk.{0, 0} Bool (@zg)); let zfG := (@_root_.List.isEmpty.{0} (@zc)); let zfH := (@zdf Bool (@zfG) (@zY));
            let zfI := (@dc24 (@zc) (@zh)); let zfJ := (@zdt Bool (@zk) (@zi) (@dc7) (@zY) (@zfG) (@zfI) (@zdw)); let zfK := (@zJ (@zfD) (@zk) (@zfE) ((@(fun (_pt_v21 : (@zg)) => (@zfF (@zfH (@_pt_v21)) (@zdi (@_pt_v21))))) :) (@zds Bool (@zg) (@zk) (@dc7) (@zk) (@zfH) (@zdi) (@zfJ) (@zdy))); let zfL := (@zC (@zfK));
            let zfM := (@zA (@zfL)); let zfN := (@zb (@zfM) (@zG)); let zfO := (@dc8 (@zfD)); let zfP := (@zfO (@zg)); let zfQ := (@_root_.ite.{1} (@zg)); let zfR := (@_root_.Eq.{1} Bool); let zfS := (@_root_.Prod.fst.{0, 0} Bool (@zg)); let zfT := (@_root_.Prod.snd.{0, 0} Bool (@zg)); let zfU := (@_root_.List.tail.{0} (@zc));
            let zfV := (@zdf (@zd) (@zfU) (@zY)); let zfW := (@(fun («xs» : (@zd)) => (@_root_.List.headD.{0} (@zc) (@«xs») (@zo)))); let zfX := (@zdf (@zc) ((@zfW) :) (@zY)); let zfY := (@(fun (_pt_v23 : (@zg)) => (@zU (@zfX (@_pt_v23)) (@zW (@_pt_v23))))); let zfZ := (@zda (@zM) (@zc) (@zS) ((@zfY) :));
            let zga := (@(fun (_pt_v25 : (@zg)) => (@zm (@zfV (@_pt_v25)) (@zfZ (@_pt_v25))))); let zgb := (@dc30 (@zc) (@zh)); let zgc := (@zdt (@zd) (@zk) (@zi) (@zi) (@zY) (@zfU) (@zgb) (@zdw)); let zgd := (@dc25 (@zc) (@zh) (@zo)); let zge := (@zdt (@zc) (@zk) (@zi) (@zh) (@zY) ((@zfW) :) (@zgd) (@zdw));
            let zgf := (@zds (@zc) (@zc) (@zk) (@zh) (@zh) (@zfX) (@zW) (@zge) (@zdE)); let zgg := (@zdk (@zM) (@zc) (@zk) (@zba) (@zh) ((@zfY) :) (@zS) (@zbd) (@zgf)); let zgh := (@zds (@zd) (@zc) (@zk) (@zi) (@zh) (@zfV) (@zfZ) (@zgc) (@zgg)); let zgi := (@zfP (@zfE) (@zk) ((@(fun (_pt_v22 : (@zfD)) => (@(let zgj := (@zfS (@_pt_v22));
            let zgk := (@zfT (@_pt_v22)); (@zfQ (@zfR (@zgj) Bool.true) (@_root_.instDecidableEqBool (@zgj) Bool.true) (@zdi (@zgk)) (@zm (@zfV (@zgk)) (@zfZ (@zgk)))))))) :) (@dc10 (@zg) (@zg) (@zk) (@zk) ((@zga) :) (@zdi) (@zgh) (@zdy))); let zgl := (@zdW (@zfD) (@zdP) (@zfE));
            let zgm := (@zgl ((@(fun (_pt_v26 : (@zdN)) => (@zfF (@zfH (@zdZ (@_pt_v26))) (@zdi (@zeb (@_pt_v26)))))) :) (@zec Bool (@zg) (@zk) (@dc7) (@zk) (@zfH) (@zg) (@zk) (@zdi) (@zfJ) (@zdy))); let zgn := (@zdM Bool); let zgo := (@zdO Bool (@zk) (@dc7)); let zgp := (@zdW (@zgn) (@zdP) (@zgo));
            let zgq := (@(fun (_pt_v27 : (@zgn)) => (@zdQ Bool (@zdi (@zdY Bool (@_pt_v27))) (@zea Bool (@_pt_v27))))); let zgr := (@_root_.Prod.swap.{0, 0} Bool (@zg)); let zgs := (@(fun (_pt_v28 : (@zdN)) => (@zfF (@zfH (@zdZ (@_pt_v28))) (@zeb (@_pt_v28))))); let zgt := (@zej (@zfD) (@zgn) (@zgr) ((@zgs) :));
            let zgu := (@zeq Bool (@zk) (@zk) (@zdi) (@zdy) (@dc7)); let zgv := (@dc38 Bool (@zg) (@dc7) (@zk)); let zgw := (@zep Bool (@zg) (@zk) (@dc7) (@zfH) (@zfJ) (@zk)); let zgx := (@zeo (@zfD) (@zgn) (@zdP) (@zfE) (@zgo) ((@zgs) :) (@zgr) (@zgv) (@zgw));
            let zgy := (@zgp (@zej (@zgn) (@zgn) ((@zgq) :) (@zgt)) (@zeo (@zgn) (@zgn) (@zdP) (@zgo) (@zgo) (@zgt) ((@zgq) :) (@zgu) (@zgx))); let zgz := (@zC (@zgy)); let zgA := (@zA (@zgz)); let zgB := (@zb (@zgA) (@zG)); let zgC := (@dc8 (@zgn)); let zgD := (@zgC (@zfD) (@zgo) (@zfE) (@zeA Bool) (@zeB Bool (@zk) (@dc7)));
            let zgE := (@zgp (@zgt) (@zgx)); let zgF := (@zC (@zgE)); let zgG := (@zA (@zgF)); let zgH := (@zb (@zgG) (@zG)); let zgI := (@zgC (@zgn) (@zgo) (@zgo) ((@zgq) :) (@zgu)); let zgJ := (@zgl ((@zgs) :) (@zgw)); let zgK := (@zC (@zgJ)); let zgL := (@zA (@zgK)); let zgM := (@zb (@zgL) (@zG));
            let zgN := (@zfO (@zgn) (@zfE) (@zgo) (@zgr) (@zgv)); let zgO := (@zJ Bool (@zk) (@dc7) (@zfH) (@zfJ)); let zgP := (@zcq (@zgO)); let zgQ := (@zeP (@zi)); let zgR := (@zgQ (@zY) (@zdw)); let zgS := (@zC (@zgR)); let zgT := (@zA (@zgS)); let zgU := (@zb (@zgT) (@zG)); let zgV := (@dc0 (@zb (@zgR) (@zgU)));
            let zgW := (@ze Bool (@zi) (@dc7) (@zfG) (@zfI)); let zgX := (@zbD (@zgR) (@zbf) (@zbf) (@dc5) (@zeV)); let zgY := (@dc0 (@zgR) (@zgU) (@zbf) (@zbf) (@zeV) (@dc0 (@zgT) (@zG) (@zbf) (@zbx) (@zbB (@zgS) (@zbx) (@zbf) (@zbC) (@zgX)) (@zbF))); let zgZ := (@_root_.Sum.{0, 0} Unit (@zbG));
            let zha := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.sumCode Unit (@zbG) (@dc42) (@zbH)); let zhb := (@ze (@zgZ) (@zi) (@zha) (@dc45 (@zc)) (@dc31 (@zc) (@zh))); let zhc := (@zC (@zhb)); let zhd := (@zA (@zhc)); let zhe := (@zb (@zhd) (@zG)); let zhf := (@dc0 (@zb (@zhb) (@zhe))); let zhg := (@dc8 (@zgZ));
            let zhh := (@_root_.Sum.elim.{0, 0, 1} Unit (@zbG)); let zhi := (@(fun (_pt_v29 : Unit) => Bool.true)); let zhj := (@(fun (_pt_v30 : (@zbG)) => Bool.false)); let zhk := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.casesSum Unit (@zbG)); let zhl := (@dc13 Unit); let zhm := (@zhl Bool (@dc42) (@dc7) Bool.true);
            let zhn := (@dc13 (@zbG) Bool (@zbH) (@dc7) Bool.false); let zho := (@zhg Bool (@zha) (@dc7) (@zhh Bool ((@zhi) :) ((@zhj) :)) (@zhk Bool (@dc42) (@zbH) (@dc7) ((@zhi) :) ((@zhj) :) (@zhm) (@zhn))); let zhp := (@zbD (@zhb) (@zbf) (@zbx) (@dc5) (@zcx));
            let zhq := (@dc0 (@zhb) (@zhe) (@zbx) (@zbf) (@zcx) (@dc0 (@zhd) (@zG) (@zbf) (@zbx) (@zbB (@zhc) (@zbx) (@zbf) (@zbC) (@zhp)) (@zbF))); let zhr := (@dc8 Unit); let zhs := (@zhr Bool (@dc42) (@dc7) ((@zhi) :)); let zht := (@dc36 Unit); let zhu := (@zhs (@zht Bool (@dc42) (@dc7) ((@zhi) :) (@zhm)));
            let zhv := (@zcb Bool (@zbH) (@dc7) ((@zhj) :)); let zhw := (@dc36 (@zbG)); let zhx := (@zhv (@zhw Bool (@zbH) (@dc7) ((@zhj) :) (@zhn))); let zhy := (@zhs (@zhm)); let zhz := (@zfw (@zhy)); let zhA := (@zcO (@zcP (@dc7 Bool.true)) (@zF)); let zhB := (@zhv (@zhn)); let zhC := (@zfw (@zhB));
            let zhD := (@zcO (@zcP (@dc7 Bool.false)) (@zF));
            let zhE := (@dc0 (@zcp (@zgP)) (@zcv) (@zbf) (@zbx) (@zbu (@zgP) (@zbf) (@zbf) (@zby) (@zcw (@zgO) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@zgW) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@zgW) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zho) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zho) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zhu) (@zhx)) (@zdo) (@zbf) (@zbx) (@dc0 (@zhu) (@zhx) (@zbf) (@zbf) (@dc0 (@zft (@zhz)) (@zz) (@zbf) (@zbx) (@zfz (@zhz) (@zbf) (@zbf) (@zfA) (@zfB (@zhy) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zhA)) (@zbf) (@zbx) (@zcR) (@dc1 (@zhA))))) (@zbC)) (@dc0 (@zft (@zhC)) (@zz) (@zbf) (@zbx) (@zfz (@zhC) (@zbf) (@zbf) (@zfA) (@zfB (@zhB) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zhD)) (@zbf) (@zbx) (@zcR) (@dc1 (@zhD))))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy));
            let zhF := (@zbD (@zgJ) (@zbf) (@zbf) (@dc5) (@zhE)); let zhG := (@dc0 (@zb (@zgJ) (@zgM)) (@zI (@zgN) (@zgK)) (@zbf) (@zbf) (@dc0 (@zgJ) (@zgM) (@zbf) (@zbf) (@zhE) (@dc0 (@zgL) (@zG) (@zbf) (@zbx) (@zbB (@zgK) (@zbx) (@zbf) (@zbC) (@zhF)) (@zbF))) (@dc2 (@zgN) (@zgK) (@zbf) (@zbf) (@zcG) (@zhF)));
            let zhH := (@zbD (@zgE) (@zbf) (@zbf) (@dc5) (@zhG)); let zhI := (@dc0 (@zb (@zgE) (@zgH)) (@zI (@zgI) (@zgF)) (@zbf) (@zbf) (@dc0 (@zgE) (@zgH) (@zbf) (@zbf) (@zhG) (@dc0 (@zgG) (@zG) (@zbf) (@zbx) (@zbB (@zgF) (@zbx) (@zbf) (@zbC) (@zhH)) (@zbF))) (@dc2 (@zgI) (@zgF) (@zbf) (@zbf) (@zfe) (@zhH)));
            let zhJ := (@zbD (@zgy) (@zbf) (@zbf) (@dc5) (@zhI));
            let zhK := (@zdV (@zI (@zgm) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zgm) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zgy) (@zgB)) (@zI (@zgD) (@zgz)) (@zbf) (@zbf) (@dc0 (@zgy) (@zgB) (@zbf) (@zbf) (@zhI) (@dc0 (@zgA) (@zG) (@zbf) (@zbx) (@zbB (@zgz) (@zbx) (@zbf) (@zbC) (@zhJ)) (@zbF))) (@dc2 (@zgD) (@zgz) (@zbf) (@zbf) (@zcG) (@zhJ))) (@zee)));
            let zhL := (@zbD (@zfK) (@zbf) (@zbf) (@dc5) (@zhK)); let zhM := (@_root_.List.cons.{0} Bool); let zhN := (@zhM Bool.false); let zhO := (@(fun (_pt_v32 : (@zfD)) => (@zhM (@zfS (@_pt_v32)) (@zhN (@zk (@zfT (@_pt_v32)))))));
            let zhP := (@zfO (@zfD) ((@(fun (_pt_v31 : (@zfD)) => (@zhM Bool.true (@zhM (@zfS (@_pt_v31)) (@zhN (@zk (@zfT (@_pt_v31)))))))) :) ((@zhO) :) (@_root_.id.{1} (@zfD)) (@dc41 (@zfD) ((@zhO) :) Bool.true)); let zhQ := (@zC (@zhP)); let zhR := (@zA (@zhQ)); let zhS := (@zb (@zhR) (@zG)); let zhT := (@zda (@zg) (@zg));
            let zhU := (@zhT (@zdi) (@zdi)); let zhV := (@zhT ((@zga) :) (@zdi)); let zhW := (@(fun (_pt_v34 : (@zg)) => (@zhN (@zk (@_pt_v34))))); let zhX := (@zdk (@zg) (@zg) ((@zhW) :) (@zk) (@zk) (@zdi)); let zhY := (@dc41 (@zg) (@zk) Bool.false); let zhZ := (@zhX ((@zga) :) (@zgh) (@zhY)); let zia := (@zhX (@zdi) (@zdy) (@zhY));
            let zib := (@zfP ((@zhO) :) (@zk) ((@(fun (_pt_v33 : (@zfD)) => (@(let zic := (@zfS (@_pt_v33)); let zid := (@zfT (@_pt_v33)); (@zfQ (@zfR (@zic) Bool.true) (@_root_.instDecidableEqBool (@zic) Bool.true) (@zhU (@zid)) (@zhV (@zid))))))) :) (@dc11 (@zg) (@zg) ((@zhW) :) (@zk) (@zhV) (@zhU) (@zhZ) (@zia)));
            let zie := (@zbD (@zhP) (@zbf) (@zbx) (@dc5) (@zbF)); let zif := (@zcY ((@zhW) :) (@zk)); let zig := (@zif (@zhV)); let zih := (@dc36 (@zg) (@zg) ((@zhW) :) (@zk)); let zii := (@zig (@zih (@zhV) (@zhZ))); let zij := (@zif (@zhU)); let zik := (@zij (@zih (@zhU) (@zia))); let zil := (@zig (@zhZ)); let zim := (@zfw (@zil));
            let zin := (@zif (@zdi) (@zhY)); let zio := (@zC (@zin)); let zip := (@zA (@zio)); let ziq := (@zb (@zip) (@zG)); let zir := (@dc0 (@zb (@zin) (@ziq))); let zis := (@zcZ ((@zga) :) (@zgh)); let zit := (@zbD (@zin) (@zbf) (@zbx) (@dc5) (@zbF));
            let ziu := (@dc0 (@zin) (@ziq) (@zbx) (@zbf) (@zbF) (@dc0 (@zip) (@zG) (@zbf) (@zbx) (@zbB (@zio) (@zbx) (@zbf) (@zbC) (@zit)) (@zbF)));
            let ziv := (@zdW (@zg) (@zdP) (@zk) ((@(fun (_pt_v35 : (@zdN)) => (@zm (@zfV (@zdZ (@_pt_v35))) (@zfZ (@zeb (@_pt_v35)))))) :) (@zec (@zd) (@zg) (@zk) (@zi) (@zk) (@zfV) (@zc) (@zh) (@zfZ) (@zgc) (@zgg))); let ziw := (@zdM (@zd));
            let zix := (@(fun (_pt_v36 : (@ziw)) => (@zbK (@zfZ (@zdY (@zd) (@_pt_v36))) (@zea (@zd) (@_pt_v36))))); let ziy := (@zf (@zg)); let ziz := (@zbM (@zg)); let ziA := (@(fun (_pt_v37 : (@zdN)) => (@zl (@zg) (@zfV (@zdZ (@_pt_v37))) (@zeb (@_pt_v37))))); let ziB := (@zej (@ziy) (@ziw) (@ziz) ((@ziA) :));
            let ziC := (@zdO (@zd) (@zk) (@zi)); let ziD := (@zep (@zc)); let ziE := (@ziD (@zd) (@zk) (@zh) (@zfZ) (@zgg) (@zi)); let ziF := (@zj (@zg) (@zi) (@zk)); let ziG := (@zbT (@zg) (@zi) (@zk)); let ziH := (@zep (@zd) (@zg) (@zk) (@zi) (@zfV) (@zgc) (@zk));
            let ziI := (@zeo (@ziy) (@ziw) (@zdP) (@ziF) (@ziC) ((@ziA) :) (@ziz) (@ziG) (@ziH)); let ziJ := (@zdW (@zbG) (@zdP) (@zbH) (@zej (@ziw) (@zbG) ((@zix) :) (@ziB)) (@zeo (@ziw) (@zbG) (@zdP) (@ziC) (@zbH) (@ziB) ((@zix) :) (@ziE) (@ziI))); let ziK := (@zC (@ziJ)); let ziL := (@zA (@ziK)); let ziM := (@zb (@ziL) (@zG));
            let ziN := (@zdW (@ziw) (@zdP) (@ziC) (@ziB) (@ziI)); let ziO := (@zC (@ziN)); let ziP := (@zA (@ziO)); let ziQ := (@zb (@ziP) (@zG)); let ziR := (@dc8 (@ziw) (@zbG) (@ziC) (@zbH) ((@zix) :) (@ziE)); let ziS := (@zdW (@ziy) (@zdP) (@ziF) ((@ziA) :) (@ziH)); let ziT := (@zC (@ziS)); let ziU := (@zA (@ziT));
            let ziV := (@zb (@ziU) (@zG)); let ziW := (@dc8 (@ziy) (@ziw) (@ziF) (@ziC) (@ziz) (@ziG)); let ziX := (@zgQ (@zfV) (@zgc)); let ziY := (@zcq (@ziX)); let ziZ := (@zcr (@zfU) (@zgb)); let zja := (@_root_.List.nil.{0} (@zc)); let zjb := (@(fun (_pt_v38 : Unit) => (@zja))); let zjc := (@zO (@zd));
            let zjd := (@zhl (@zd) (@dc42) (@zi) (@zja)); let zje := (@dc35 (@zc) (@zd) (@zh) (@zi)); let zjf := (@zhg (@zd) (@zha) (@zi) (@zhh (@zd) ((@zjb) :) (@zjc)) (@zhk (@zd) (@dc42) (@zbH) (@zi) ((@zjb) :) (@zjc) (@zjd) (@zje))); let zjg := (@zhr (@zd) (@dc42) (@zi) ((@zjb) :));
            let zjh := (@zjg (@zht (@zd) (@dc42) (@zi) ((@zjb) :) (@zjd))); let zji := (@zcb (@zd) (@zbH) (@zi) (@zjc)); let zjj := (@zji (@zhw (@zd) (@zbH) (@zi) (@zjc) (@zje))); let zjk := (@zjg (@zjd)); let zjl := (@zfw (@zjk)); let zjm := (@zcO (@zcP (@zi (@zja))) (@zF)); let zjn := (@zji (@zje)); let zjo := (@zfw (@zjn));
            let zjp := (@zC (@zcc)); let zjq := (@zA (@zjp)); let zjr := (@zb (@zjq) (@zG)); let zjs := (@zbD (@zcc) (@zbf) (@zbf) (@dc5) (@zcG));
            let zjt := (@dc0 (@zcp (@ziY)) (@zcv) (@zbf) (@zbx) (@zbu (@ziY) (@zbf) (@zbf) (@zby) (@zcw (@ziX) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@ziZ) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@ziZ) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zjf) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zjf) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zjh) (@zjj)) (@zdo) (@zbf) (@zbx) (@dc0 (@zjh) (@zjj) (@zbf) (@zbf) (@dc0 (@zft (@zjl)) (@zz) (@zbf) (@zbx) (@zfz (@zjl) (@zbf) (@zbf) (@zfA) (@zfB (@zjk) (@zbx) (@zbf) (@zfC) (@zcN (@zw (@zjm)) (@zbf) (@zbx) (@zcR) (@dc1 (@zjm))))) (@zbC)) (@dc0 (@zft (@zjo)) (@zz) (@zbf) (@zbx) (@zfz (@zjo) (@zbf) (@zbf) (@zfA) (@zfB (@zjn) (@zbx) (@zbf) (@zfC) (@dc0 (@zb (@zcc) (@zjr)) (@zI (@zgR) (@zjp)) (@zbf) (@zbf) (@dc0 (@zcc) (@zjr) (@zbf) (@zbf) (@zcG) (@dc0 (@zjq) (@zG) (@zbf) (@zbx) (@zbB (@zjp) (@zbx) (@zbf) (@zbC) (@zjs)) (@zbF))) (@dc2 (@zgR) (@zjp) (@zbf) (@zbf) (@zeV) (@zjs))))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy));
            let zju := (@zbD (@ziS) (@zbf) (@zbf) (@dc5) (@zjt)); let zjv := (@dc0 (@zb (@ziS) (@ziV)) (@zI (@ziW) (@ziT)) (@zbf) (@zbf) (@dc0 (@ziS) (@ziV) (@zbf) (@zbf) (@zjt) (@dc0 (@ziU) (@zG) (@zbf) (@zbx) (@zbB (@ziT) (@zbx) (@zbf) (@zbC) (@zju)) (@zbF))) (@dc2 (@ziW) (@ziT) (@zbf) (@zbf) (@zcG) (@zju)));
            let zjw := (@zbD (@ziN) (@zbf) (@zbf) (@dc5) (@zjv)); let zjx := (@zK (@zfZ) (@zgg)); let zjy := (@zcq (@zjx)); let zjz := (@zJ (@zM) (@zk) (@zba) ((@zfY) :) (@zgf)); let zjA := (@zC (@zjz)); let zjB := (@zA (@zjA)); let zjC := (@zb (@zjB) (@zG)); let zjD := (@dc8 (@zM)); let zjE := (@zjD (@zc) (@zba) (@zh));
            let zjF := (@zjE (@zS) (@zbd)); let zjG := (@zdW (@zM) (@zdP) (@zba)); let zjH := (@zjG ((@(fun (_pt_v39 : (@zdN)) => (@zU (@zfX (@zdZ (@_pt_v39))) (@zW (@zeb (@_pt_v39)))))) :) (@zec (@zc) (@zg) (@zk) (@zh) (@zk) (@zfX) (@zc) (@zh) (@zW) (@zge) (@zdE))); let zjI := (@zdM (@zc));
            let zjJ := (@(fun (_pt_v40 : (@zjI)) => (@zU (@zW (@zdY (@zc) (@_pt_v40))) (@zea (@zc) (@_pt_v40))))); let zjK := (@zL (@zg)); let zjL := (@zQ (@zg)); let zjM := (@(fun (_pt_v41 : (@zdN)) => (@zT (@zg) (@zfX (@zdZ (@_pt_v41))) (@zeb (@_pt_v41))))); let zjN := (@zej (@zjK) (@zjI) (@zjL) ((@zjM) :));
            let zjO := (@zdO (@zc) (@zk) (@zh)); let zjP := (@ziD (@zc) (@zk) (@zh) (@zW) (@zdE) (@zh)); let zjQ := (@zZ (@zg) (@zh) (@zk)); let zjR := (@zbb (@zg) (@zh) (@zk)); let zjS := (@ziD (@zg) (@zk) (@zh) (@zfX) (@zge) (@zk)); let zjT := (@zeo (@zjK) (@zjI) (@zdP) (@zjQ) (@zjO) ((@zjM) :) (@zjL) (@zjR) (@zjS));
            let zjU := (@zjG (@zej (@zjI) (@zM) ((@zjJ) :) (@zjN)) (@zeo (@zjI) (@zM) (@zdP) (@zjO) (@zba) (@zjN) ((@zjJ) :) (@zjP) (@zjT))); let zjV := (@zC (@zjU)); let zjW := (@zA (@zjV)); let zjX := (@zb (@zjW) (@zG)); let zjY := (@zjD (@zM) (@zba) (@zba) (@zR) (@zbc)); let zjZ := (@zdW (@zjI) (@zdP) (@zjO) (@zjN) (@zjT));
            let zka := (@zC (@zjZ)); let zkb := (@zA (@zka)); let zkc := (@zb (@zkb) (@zG)); let zkd := (@dc8 (@zjI) (@zM) (@zjO) (@zba) ((@zjJ) :) (@zjP)); let zke := (@zdW (@zjK) (@zdP) (@zjQ) ((@zjM) :) (@zjS)); let zkf := (@zC (@zke)); let zkg := (@zA (@zkf)); let zkh := (@zb (@zkg) (@zG));
            let zki := (@dc8 (@zjK) (@zjI) (@zjQ) (@zjO) (@zjL) (@zjR)); let zkj := (@zK (@zfX) (@zge)); let zkk := (@zcq (@zkj)); let zkl := (@zcJ ((@zfW) :) (@zgd)); let zkm := (@(fun (_pt_v42 : Unit) => (@zo))); let zkn := (@zN (@zd)); let zko := (@zhl (@zc) (@dc42) (@zh) (@zo)); let zkp := (@dc15 (@zc) (@zd) (@zh) (@zi));
            let zkq := (@zhg (@zc) (@zha) (@zh) (@zhh (@zc) ((@zkm) :) (@zkn)) (@zhk (@zc) (@dc42) (@zbH) (@zh) ((@zkm) :) (@zkn) (@zko) (@zkp))); let zkr := (@zhr (@zc) (@dc42) (@zh) ((@zkm) :)); let zks := (@zkr (@zht (@zc) (@dc42) (@zh) ((@zkm) :) (@zko))); let zkt := (@zcb (@zc) (@zbH) (@zh) (@zkn));
            let zku := (@zkt (@zhw (@zc) (@zbH) (@zh) (@zkn) (@zkp))); let zkv := (@zkr (@zko)); let zkw := (@zfw (@zkv)); let zkx := (@zkt (@zkp)); let zky := (@zfw (@zkx));
            let zkz := (@dc0 (@zcp (@zkk)) (@zcv) (@zbf) (@zbx) (@zbu (@zkk) (@zbf) (@zbf) (@zby) (@zcw (@zkj) (@zbx) (@zbf) (@zbz) (@zgV (@zI (@zkl) (@zgS)) (@zbf) (@zbf) (@zgY) (@dc2 (@zkl) (@zgS) (@zbf) (@zbf) (@zhf (@zI (@zkq) (@zhc)) (@zbf) (@zbf) (@zhq) (@dc2 (@zkq) (@zhc) (@zbf) (@zbf) (@dc0 (@zb (@zks) (@zku)) (@zdo) (@zbf) (@zbx) (@dc0 (@zks) (@zku) (@zbf) (@zbf) (@dc0 (@zft (@zkw)) (@zz) (@zbf) (@zbx) (@zfz (@zkw) (@zbf) (@zbf) (@zfA) (@zfB (@zkv) (@zbx) (@zbf) (@zfC) (@zcS))) (@zbC)) (@dc0 (@zft (@zky)) (@zz) (@zbf) (@zbx) (@zfz (@zky) (@zbf) (@zbf) (@zfA) (@zfB (@zkx) (@zbx) (@zbf) (@zfC) (@zeV))) (@zbC))) (@zcx)) (@zhp))) (@zgX))))) (@zcy));
            let zkA := (@zbD (@zke) (@zbf) (@zbf) (@dc5) (@zkz)); let zkB := (@dc0 (@zb (@zke) (@zkh)) (@zI (@zki) (@zkf)) (@zbf) (@zbf) (@dc0 (@zke) (@zkh) (@zbf) (@zbf) (@zkz) (@dc0 (@zkg) (@zG) (@zbf) (@zbx) (@zbB (@zkf) (@zbx) (@zbf) (@zbC) (@zkA)) (@zbF))) (@dc2 (@zki) (@zkf) (@zbf) (@zbf) (@zcG) (@zkA)));
            let zkC := (@zbD (@zjZ) (@zbf) (@zbf) (@dc5) (@zkB)); let zkD := (@zcq (@zdF)); let zkE := (@zJ (@zbG) (@zk) (@zbH) (@zbM (@zc)) (@zbT (@zc) (@zi) (@zh))); let zkF := (@zC (@zkE)); let zkG := (@zA (@zkF)); let zkH := (@zb (@zkG) (@zG)); let zkI := (@zbD (@zkE) (@zbf) (@zbf) (@dc5) (@zcG));
            let zkJ := (@dc0 (@zb (@zkE) (@zkH)) (@zI (@zkx) (@zkF)) (@zbf) (@zbf) (@dc0 (@zkE) (@zkH) (@zbf) (@zbf) (@zcG) (@dc0 (@zkG) (@zG) (@zbf) (@zbx) (@zbB (@zkF) (@zbx) (@zbf) (@zbC) (@zkI)) (@zbF))) (@dc2 (@zkx) (@zkF) (@zbf) (@zbf) (@zeV) (@zkI)));
            let zkK := (@dc0 (@zb (@zjZ) (@zkc)) (@zI (@zkd) (@zka)) (@zbf) (@zbf) (@dc0 (@zjZ) (@zkc) (@zbf) (@zbf) (@zkB) (@dc0 (@zkb) (@zG) (@zbf) (@zbx) (@zbB (@zka) (@zbx) (@zbf) (@zbC) (@zkC)) (@zbF))) (@dc2 (@zkd) (@zka) (@zbf) (@zbf) (@dc0 (@zcp (@zkD)) (@zcv) (@zbf) (@zbx) (@zbu (@zkD) (@zbf) (@zbf) (@zby) (@zcw (@zdF) (@zbx) (@zbf) (@zbz) (@zkJ))) (@zcy)) (@zkC)));
            let zkL := (@zbD (@zjU) (@zbf) (@zbf) (@dc5) (@zkK));
            let zkM := (@zdV (@zI (@zjH) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@zjH) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@zjU) (@zjX)) (@zI (@zjY) (@zjV)) (@zbf) (@zbf) (@dc0 (@zjU) (@zjX) (@zbf) (@zbf) (@zkK) (@dc0 (@zjW) (@zG) (@zbf) (@zbx) (@zbB (@zjV) (@zbx) (@zbf) (@zbC) (@zkL)) (@zbF))) (@dc2 (@zjY) (@zjV) (@zbf) (@zbf) (@zcG) (@zkL))) (@zee)));
            let zkN := (@zbD (@zjz) (@zbf) (@zbf) (@dc5) (@zkM)); let zkO := (@zC (@zjY)); let zkP := (@zA (@zkO)); let zkQ := (@zb (@zkP) (@zG)); let zkR := (@zjE ((@zP) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.append)); let zkS := (@zbD (@zjY) (@zbf) (@zbf) (@dc5) (@zcG));
            let zkT := (@dc0 (@zb (@ziN) (@ziQ)) (@zI (@ziR) (@ziO)) (@zbf) (@zbf) (@dc0 (@ziN) (@ziQ) (@zbf) (@zbf) (@zjv) (@dc0 (@ziP) (@zG) (@zbf) (@zbx) (@zbB (@ziO) (@zbx) (@zbf) (@zbC) (@zjw)) (@zbF))) (@dc2 (@ziR) (@ziO) (@zbf) (@zbf) (@dc0 (@zcp (@zjy)) (@zcv) (@zbf) (@zbx) (@zbu (@zjy) (@zbf) (@zbf) (@zby) (@zcw (@zjx) (@zbx) (@zbf) (@zbz) (@dc0 (@zb (@zjz) (@zjC)) (@zI (@zjF) (@zjA)) (@zbf) (@zbf) (@dc0 (@zjz) (@zjC) (@zbf) (@zbf) (@zkM) (@dc0 (@zjB) (@zG) (@zbf) (@zbx) (@zbB (@zjA) (@zbx) (@zbf) (@zbC) (@zkN)) (@zbF))) (@dc2 (@zjF) (@zjA) (@zbf) (@zbf) (@dc0 (@zb (@zjY) (@zkQ)) (@zI (@zkR) (@zkO)) (@zbf) (@zbf) (@dc0 (@zjY) (@zkQ) (@zbf) (@zbf) (@zcG) (@dc0 (@zkP) (@zG) (@zbf) (@zbx) (@zbB (@zkO) (@zbx) (@zbf) (@zbC) (@zkS)) (@zbF))) (@dc2 (@zkR) (@zkO) (@zbf) (@zbf) (@zfq (@zbw) (@zbf) (@zbx) (@zfr) (@zbz)) (@zkS))) (@zkN))))) (@zcy)) (@zjw)));
            let zkU := (@zbD (@ziJ) (@zbf) (@zbf) (@dc5) (@zkT)); let zkV := (@zij (@zia)); let zkW := (@zfw (@zkV));
            let zkX := (@dc0 (@zb (@zdG) (@zdJ)) (@zI (@zdL) (@zdH)) (@zbf) (@zF) (@dc0 (@zdG) (@zdJ) (@zbf) (@zbf) (@zfh) (@dc0 (@zdI) (@zG) (@zbf) (@zbx) (@zbB (@zdH) (@zbx) (@zbf) (@zbC) (@zfi)) (@zbF))) (@dc2 (@zdL) (@zdH) (@zF) (@zbf) (@dc0 (@zb (@zfj) (@zfo)) (@zw (@zfp)) (@zF) (@zbx) (@zfq (@zfo) (@zbf) (@zF) (@zfr) (@dc3 (@zB) (@zfn) (@zbf) (@zbf) (@dc5) (@dc0 (@zfm) (@zdo) (@zbf) (@zbx) (@dc2 (@zfl) (@zdq) (@zbf) (@zbf) (@dc0 (@zft (@zfy)) (@zz) (@zbf) (@zbx) (@zfz (@zfy) (@zbf) (@zbf) (@zfA) (@zfB (@zfx) (@zbx) (@zbf) (@zfC) (@dc0 (@zb (@zfK) (@zfN)) (@zI (@zgi) (@zfL)) (@zbf) (@zbf) (@dc0 (@zfK) (@zfN) (@zbf) (@zbf) (@zhK) (@dc0 (@zfM) (@zG) (@zbf) (@zbx) (@zbB (@zfL) (@zbx) (@zbf) (@zbC) (@zhL)) (@zbF))) (@dc2 (@zgi) (@zfL) (@zbf) (@zbf) (@dc0 (@zb (@zhP) (@zhS)) (@zI (@zib) (@zhQ)) (@zbf) (@zbf) (@dc0 (@zhP) (@zhS) (@zbx) (@zbf) (@zbF) (@dc0 (@zhR) (@zG) (@zbf) (@zbx) (@zbB (@zhQ) (@zbx) (@zbf) (@zbC) (@zie)) (@zbF))) (@dc2 (@zib) (@zhQ) (@zbf) (@zbf) (@dc0 (@zb (@zii) (@zik)) (@zdo) (@zbf) (@zbx) (@dc0 (@zii) (@zik) (@zbf) (@zbf) (@dc0 (@zft (@zim)) (@zz) (@zbf) (@zbx) (@zfz (@zim) (@zbf) (@zbf) (@zfA) (@zfB (@zil) (@zbx) (@zbf) (@zfC) (@zir (@zI (@zis) (@zio)) (@zbf) (@zbf) (@ziu) (@dc2 (@zis) (@zio) (@zbf) (@zbf) (@zdV (@zI (@ziv) (@zdS)) (@zbf) (@zbf) (@zef) (@dc2 (@ziv) (@zdS) (@zbf) (@zbf) (@dc0 (@zb (@ziJ) (@ziM)) (@zcd (@ziK)) (@zbf) (@zbf) (@dc0 (@ziJ) (@ziM) (@zbf) (@zbf) (@zkT) (@dc0 (@ziL) (@zG) (@zbf) (@zbx) (@zbB (@ziK) (@zbx) (@zbf) (@zbC) (@zkU)) (@zbF))) (@zcV (@ziK) (@zbf) (@zbf) (@zcG) (@zkU))) (@zee))) (@zit))))) (@zbC)) (@dc0 (@zft (@zkW)) (@zz) (@zbf) (@zbx) (@zfz (@zkW) (@zbf) (@zbf) (@zfA) (@zfB (@zkV) (@zbx) (@zbf) (@zfC) (@zir (@zI (@zfc) (@zio)) (@zbf) (@zbx) (@ziu) (@dc2 (@zfc) (@zio) (@zbx) (@zbf) (@zcx) (@zit))))) (@zbC))) (@zcx)) (@zie))) (@zhL))))) (@zbC)) (@dc0 (@zdp) (@zB) (@zbf) (@zbf) (@zeX) (@dc5))) (@zcx)))) (@dc1 (@zfp))) (@zfi)));
            let zkY := (@zbD (@zdA) (@zbf) (@zF) (@dc5) (@zkX));
            (@dc0 (@zb (@zs) (@zH)) (@zI (@zbe) (@zD)) (@zbf) (@zF) (@dc0 (@zs) (@zH) (@zbf) (@zbf) (@zcW) (@dc0 (@zE) (@zG) (@zbf) (@zbx) (@zbB (@zD) (@zbx) (@zbf) (@zbC) (@zcX)) (@zbF))) (@dc2 (@zbe) (@zD) (@zF) (@zbf) (@dc0 (@zb (@zdA) (@zdD)) (@zI (@zdF) (@zdB)) (@zF) (@zF) (@dc0 (@zdA) (@zdD) (@zF) (@zF) (@zkX) (@dc0 (@zdC) (@zG) (@zF) (@zbx) (@zbB (@zdB) (@zbx) (@zF) (@zbC) (@zkY)) (@zbF))) (@dc2 (@zdF) (@zdB) (@zbf) (@zF) (@zkJ) (@zkY))) (@zcX))))))

/-- The physical transitions to flatten the supplied list of bit strings. -/
theorem cost_listJoinWords (xs : List (List Bool)) :
    listJoinWords.cost xs ≤ listJoinWords.bound.eval 1 * ((listCode id xs).length+1)^2 :=
  listJoinWords.cost_pow xs listJoinWords_degree



/-- The actual transitions on a given nested list are bounded in its own encoded length. -/
theorem cost_listFlatten {α : Type} (ea : α → List Bool) (d : α) (xss : List (List α)) :
    (listFlatten ea d).cost xss ≤ (listFlatten ea d).bound.eval 1 * ((listCode (listCode ea) xss).length+1)^5 :=
  (listFlatten ea d).cost_pow xss (listFlatten_degree ea d)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  listJoinWords_degree
  cost_listJoinWords
  listFlatten_degree
  cost_listFlatten)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedRecordSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,OAI.Computability.BorderVNP.CellSparse.Packet.Emit.litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitStatementCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxMapMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith_sweepPrinter (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith_sweepPrinter)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitListCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- A uniform bound on the actual native cost and both local port words. Its degree is a
constant of the fixed finite procedure, independent of the directory, wire bank and input order. -/
theorem printer_meter (mode : Pass) : ∃ C j : ℕ, ∀ x : Input,
    (printer mode).meter x ≤ C*((code x).length+1)^j := by
  let p := printer mode
  refine ⟨4*(p.bound.eval 1+1),p.bound.natDegree+1,?_⟩
  intro x
  have hc := p.cost_pow x (Nat.le_refl _)
  have hout := p.output_length_le x
  have hb := Procedure.clock_eval_pow p.bound (code x).length
  have h1 : (code x).length+1 ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.le_self_pow (by omega) _
  have h2 : ((code x).length+1)^p.bound.natDegree ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (p.bound.eval 1) h2
  change p.cost x+(code x).length+_+1 ≤ _
  change _ ≤ (code x).length+p.bound.eval (code x).length at hout
  nlinarith only [hc,hout,hb,h1,h3,Nat.zero_le (p.bound.eval 1 * ((code x).length+1)^(p.bound.natDegree+1))]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitSequenceCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- A sequence printer invokes its actual row printer once per stored row. Only the
compact printed word of each row is retained, before their final concatenation. -/
theorem meter_sequenceMapIdx {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ K : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → Stmt}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (CellMacro.Generator.serialized 8 (f x i (rows x)[i])).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (sequenceMapIdx d hl hf).meter x ≤ K*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := meter_flatMapIdxList ea eb d
  refine ⟨K,?_⟩
  intro rows f hl hf x L C hL hC
  unfold sequenceMapIdx
  rw [meter_congrFun]
  exact hK (f:=fun x i b => CellMacro.Generator.serialized 8 (f x i b)) hl hf x hL hC

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxResolutionMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

private theorem measured_oneWeight :
    Procedure.Measured (fun x => (prodCode emptyCode blockCode x).length) 9 OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight id := by
  unfold OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight
  apply Procedure.Measured.comp
  · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H := 1) (by simp)
  · apply Procedure.Measured.reparam measured_blockMultiplicity _ (H:=1)
    intro x
    simp only [prodCode,pairBits_length,id_eq,Nat.one_mul]
    omega

private theorem measured_weights : Procedure.Measured blockSpan 30 OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights id := by
  unfold OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (by decide)))) (H:=1)
        (by simp [blockSpan])
    · exact measured_getBlocks
  · obtain ⟨K,hK⟩ := measured_oneWeight
    apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith_sweepPrinter (H:=3) (K:=K*2^9)
    · intro D
      have h := weights_le D.blocks
      change (prodCode emptyCode (listCode blockCode) ((),D.blocks)).length+
          (Typed.naturals (D.blocks.map fun b => b.copies*b.factors.length)).length+1 ≤ _
      simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
      omega
    · intro D b hb
      change b ∈ D.blocks at hb
      have := code_le_of_mem blockCode hb
      have hsize : (prodCode emptyCode blockCode ((),b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
        omega
      exact ((Procedure.cost_le_meter OAI.Computability.BorderVNP.CellSparse.Packet.Emit.oneWeight ((),b)).trans (hK ((),b))).trans (by
        simpa only [Nat.mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 9))

/-- Prefix computations are charged on the actual resolved directory and binary index,
even if the requested index is beyond the number of physical descriptors. -/
theorem measured_getBlockStart : Procedure.Measured (fun x => blockSpan x.1 + x.2.bits.length)
    30 getBlockStart id := by
  let s := fun x : Directory × ℕ => blockSpan x.1 + x.2.bits.length
  let d := Procedure.first Typed.directory Nat.bits
  let i := Procedure.second Typed.directory Nat.bits
  let w := OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights.comp d
  have hd : Procedure.Measured s 30 d id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (by decide)))) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hi : Procedure.Measured s 30 i id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hw : Procedure.Measured s 30 w id := by
    apply Procedure.Measured.comp _ _ _ hd
    exact Procedure.Measured.reparam measured_weights _ (H:=1) (by simp [s])
  have hk : Procedure.Measured s 30 (OAI.Computability.BorderVNP.CellSparse.Packet.Emit.takeWeights.comp (w.pair i)) id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hw hi)
    apply Procedure.Measured.enlarge (d:=9) _ (by decide)
    apply Procedure.Measured.reparam measured_takeWeights _ (H:=3)
    intro x
    have := weights_le x.1.blocks
    simp only [s,blockSpan,prodCode,pairBits_length,id_eq,Function.comp_apply]
    omega
  unfold getBlockStart
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro x
  have h := listCode_length_take_le Nat.bits x.2 (x.1.blocks.map fun b => b.copies*b.factors.length)
  have h' := weights_le x.1.blocks
  simp only [s,blockSpan,id_eq,Function.comp_apply,Nat.one_mul,Typed.naturals] at h' ⊢
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactorLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := OAI.Computability.BorderVNP.CellSparse.Packet.port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (OAI.Computability.BorderVNP.CellSparse.Packet.factor_length_le f))
         _ = _ := by ring)

/-- A fixed bound for both matrix dimensions bounds the raw one-factor packet. -/
theorem factor_words_of_tableBound (f : Factor) {A : ℕ} (ht : f.TableBound A) :
    (factor f).length ≤ 5*(A+1) := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨hw,hr⟩ := ht
    simp only [factor,vector,List.length_cons,List.length_append,List.length_nil,List.length_map]
    omega
  | unary i p => change 5 ≤ 5*(A+1); omega

namespace Emit.Local

/-- Exact local tuple length, with a separator allowance, is bounded by the table
dimension and maximum binary scalar width. -/
theorem code_length (x : Input) {A U : ℕ} (hs : ScalarFields x U)
    (hf : FactorFields x.2.2 U) (ht : x.2.2.TableBound A) :
    (code x).length+1 ≤ 512*(A+1)*(U.size+1) := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := hs
  have h := (typed_factor_length x.2.2 hf).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 32 (factor_words_of_tableBound x.2.2 ht)))
  simp only [code,paramsCode,fieldsCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [h,Nat.size_le_size s₁,Nat.size_le_size s₂,Nat.size_le_size s₃,
    Nat.size_le_size s₄,Nat.size_le_size s₅,Nat.size_le_size s₆,Nat.size_le_size s₇,
    Nat.size_le_size s₈,Nat.zero_le (A*U.size),Nat.zero_le A,Nat.zero_le U.size]

/-- The native printer depends polynomially on the actual binary scalar width.
This applies also to marker IDs whose numerical values exceed a polynomial
in the input order. -/
theorem printer_meter_fields_width (mode : Pass) (A : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U : ℕ),
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(U.size+1)^j := by
  obtain ⟨C,j,hm⟩ := printer_meter mode
  refine ⟨C*(512*(A+1))^j,j,fun x U hs hf ht => ?_⟩
  exact (hm x).trans (by
    calc C*((code x).length+1)^j ≤ C*(512*(A+1)*(U.size+1))^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left (code_length x hs hf ht) j)
         _ = _ := by rw [mul_pow,Nat.mul_assoc])

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedDirectorySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedBlockSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalVisitMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem visit_code_size (x : SweepInput × ℕ × BoxBlock) :
    (visitCode x).length+1 ≤ 8*(visitSpan x+1) := by
  have hd : (Typed.directory x.1.2).length ≤ blockSpan x.1.2 := Nat.le_add_right ..
  change (prodCode (prodCode paramsCode Typed.directory) (prodCode Nat.bits blockCode) x).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visitSpan,sweepSpan]
  omega

/-- The binary starting ordinal has length bounded by the encoded list of compact
block multiplicities, including when a block's repeat count is extremely large. -/
theorem start_bits_le (D : Directory) (i : ℕ) :
    ((D.blocks.take i).map fun b : BoxBlock => b.copies*b.factors.length).sum.bits.length ≤ blockSpan D := by
  let ws := D.blocks.map fun b => b.copies*b.factors.length
  have h := OAI.Computability.BorderVNP.CellSparse.Packet.Emit.sum_length (ws.take i) 0
  have hc := (listCode_length_take_le Nat.bits i ws).trans (OAI.Computability.BorderVNP.CellSparse.Packet.Emit.weights_le D.blocks)
  rw [List.map_take]
  change (ws.take i).sum.bits.length ≤ blockSpan D
  change ((ws.take i).sum+0).bits.length ≤ (listCode Nat.bits (ws.take i)).length+0 at h
  simp only [blockSpan,Nat.add_zero] at h ⊢
  omega

/-- The visited local argument contains no copy of the full private directory. -/
theorem visit_arg_size (x : SweepInput) (i : ℕ) (b : BoxBlock) (hb : b ∈ x.2.blocks) :
    (blockArgCode (visit x i b)).length+1 ≤ 5*(sweepSpan x+1) := by
  have h := start_bits_le x.2 i
  have hh := code_le_of_mem blockCode hb
  have hw : (listCode blockCode x.2.blocks).length ≤ blockSpan x.2 := Nat.le_add_left ..
  change (prodCode paramsCode (prodCode Nat.bits blockCode) (visit x i b)).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visit,sweepSpan]
  omega

/-- Project the sweep directory once and recover the resolved one-copy list. -/
theorem measured_sweepBlocks : Procedure.Measured sweepSpan 30
    (getBlocks.comp (Procedure.second paramsCode Typed.directory)) id := by
  apply Procedure.Measured.comp
  · apply Procedure.Measured.of_degree _ 30 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H:=3)
    intro x
    simp only [id_eq,prodCode,pairBits_length,sweepSpan,blockSpan]
    omega
  · apply Procedure.Measured.reparam measured_getBlocks _ (H:=1)
    simp [sweepSpan]

/-- The physical subroutine computing the globally correct block start costs at most
degree thirty in the true directory, sweep parameters, block and index. -/
theorem measured_visitPacket : Procedure.Measured visitSpan 30 visitPacket id := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  have hp : Procedure.Measured visitSpan 30 p id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H:=8) visit_code_size
  have hd : Procedure.Measured visitSpan 30 d id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H:=8) visit_code_size
  have hi : Procedure.Measured visitSpan 30 i id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))))))) (by decide)))) (H:=8) visit_code_size
  have hb : Procedure.Measured visitSpan 30 b id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))))))) (by decide)))) (H:=8) visit_code_size
  unfold visitPacket
  apply Procedure.Measured.pair _ _ _ hp
  apply Procedure.Measured.pair _ _ _ _ hb
  apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hd hi)
  apply Procedure.Measured.reparam measured_getBlockStart _ (H:=1)
  intro x
  simp only [visitSpan,sweepSpan,Nat.one_mul,id_eq,Function.comp_apply]
  omega

/-- An actual visit to an indexed block fits the entire sweep size within a fixed factor. -/
theorem visitSpan_le (x : SweepInput) (i : Fin x.2.blocks.length) :
    visitSpan (x,i.val,x.2.blocks[i])+1 ≤ 3*(sweepSpan x+1) := by
  have hi : i.val.bits.length ≤ i.val := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code blockCode x.2.blocks
  have hb := code_le_of_mem blockCode (List.getElem_mem i.isLt)
  change (blockCode x.2.blocks[i]).length ≤ _ at hb
  have hh := i.isLt
  simp only [visitSpan,sweepSpan,blockSpan]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- One actual box traversal, including index preparation, global prefix computation,
the chosen fragment printer, storage of compact output prefixes and concatenation.
A degree-fourteen per-fragment charge is sufficient, even when used as the bound
on the emitted fragment's own bit length. -/
theorem sweepPrinter_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ i : Fin x.2.blocks.length, (fragment mode).meter (visit x i x.2.blocks[i]) ≤
        P*(sweepSpan x+1)^14) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^2*(sweepSpan x+1)^31 := by
  let dir := Procedure.second paramsCode Typed.directory
  let rows := getBlocks.comp dir
  let step := (fragment mode).comp visitPacket
  let emit := fun (x : SweepInput) (i : ℕ) (b : BoxBlock) =>
    b.fragment (((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum) (body mode x.1)
  obtain ⟨G,hG⟩ := measured_sweepBlocks
  obtain ⟨V,hV⟩ := measured_visitPacket
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx sweepCode blockCode (⟨0,0,0,[]⟩ : BoxBlock)
  let J := 6*(V*3^30+1)
  refine ⟨Q*(G+J+4^9+64+1),?_⟩
  intro x P hP
  let t := sweepSpan x+1
  let n := x.2.blocks.length
  let a := (prodCode sweepCode (listCode blockCode) (x,x.2.blocks)).length
  let z := (P+1)^2*t^30
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hm (i j : ℕ) (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht h
  have hz : t^30 ≤ z := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hpt : P*t^14 ≤ z := Nat.mul_le_mul (by nlinarith only [Nat.zero_le (P*P)]) (hm 14 30 (by decide))
  have hn : n+1 ≤ t := by
    have h := list_length_le_code blockCode x.2.blocks
    dsimp only [n,t,sweepSpan,blockSpan]
    omega
  have ha : a+1 ≤ 4*t := by
    change (prodCode (prodCode paramsCode Typed.directory) (listCode blockCode) (x,x.2.blocks)).length+1 ≤ _
    rw [prodCode,pairBits_length,prodCode,pairBits_length]
    dsimp only [t,sweepSpan,blockSpan]
    omega
  have hstep (i : Fin x.2.blocks.length) : step.cost (x,i.val,(x.2.blocks[i.val]'i.isLt)) ≤ J*z := by
    let arg := (x,i.val,(x.2.blocks[i.val]'i.isLt))
    have h₁ := Procedure.meter_comp (fragment mode) visitPacket arg
    have hv := (hV arg).trans (Nat.mul_le_mul_left V (Nat.pow_le_pow_left (visitSpan_le x i) 30))
    rw [Nat.mul_pow,←Nat.mul_assoc] at hv
    change visitPacket.meter arg ≤ V*3^30*t^30 at hv
    have hv' := hv.trans (Nat.mul_le_mul_left (V*3^30) hz)
    have hf := (hP i).trans hpt
    change (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) ≤ z at hf
    change step.meter arg ≤ 6*(visitPacket.meter arg+(fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt))) at h₁
    exact (Procedure.cost_le_meter step arg).trans (h₁.trans (by
      change _ ≤ 6*(V*3^30+1)*z
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hv' hf)))
  have hword (i : Fin x.2.blocks.length) :
      (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤ P*t^14 := by
    have h := (fragment mode).words_le_meter (visit x i (x.2.blocks[i.val]'i.isLt))
    have hf := hP i
    change _+(CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length+1 ≤ _ at h
    exact (show (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤
      (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) by omega).trans hf
  have hseq := hQ (f:=emit) rows step x hword hstep
  let span := Procedure.tabSpan (prodCode sweepCode (listCode blockCode)) n (x,x.2.blocks) (P*t^14)
  have ht₁ : t ≤ t^15 := by simpa only [pow_one] using hm 1 15 (by decide)
  have hspan : span ≤ 8*(P+1)*t^15 := by
    change a+n+(n+1)*(P*t^14+1)+1 ≤ _
    calc
      _ ≤ 4*t+t+t*(P*t^14+1)+1 := by
        have hp := Nat.mul_le_mul_right (P*t^14+1) hn
        omega
      _ = 6*t+P*t^15+1 := by ring
      _ ≤ 7*t^15+P*t^15 := by omega
      _ ≤ 8*(P+1)*t^15 := by nlinarith only [Nat.zero_le (P*t^15),Nat.zero_le (t^15)]
  have hspan₂ := Nat.pow_le_pow_left hspan 2
  rw [show (8*(P+1)*t^15)^2 = 64*z by dsimp [z]; ring] at hspan₂
  have ha₉ := Nat.pow_le_pow_left ha 9
  rw [Nat.mul_pow] at ha₉
  have ha' := ha₉.trans (Nat.mul_le_mul_left (4^9) ((hm 9 30 (by decide)).trans hz))
  have hone : 1 ≤ z := (Nat.one_le_pow _ _ ht).trans hz
  have hrow := (hG x).trans (Nat.mul_le_mul_left G hz)
  change rows.meter x ≤ G*z at hrow
  have hwork : J*z+(a+1)^9+span^2+1 ≤ (J+4^9+64+1)*z := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hscaled := Nat.mul_le_mul hn hwork
  have hbase := Nat.le_mul_of_pos_left z (show 0 < t from ht)
  have htotal : rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1) ≤
      (G+J+4^9+64+1)*(t*z) := by
    have hR := hrow.trans (Nat.mul_le_mul_left G hbase)
    rw [Nat.mul_left_comm t (J+4^9+64+1)] at hscaled
    rw [show G+J+4^9+64+1=G+(J+4^9+64+1) by omega,Nat.add_mul G]
    exact Nat.add_le_add hR hscaled
  unfold sweepPrinter
  rw [Procedure.meter_congrFun]
  apply hseq.trans
  change Q*(rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1)) ≤ Q*(G+J+4^9+64+1)*(P+1)^2*t^31
  rw [← show Q*((G+J+4^9+64+1)*(t*z)) = Q*(G+J+4^9+64+1)*(P+1)^2*t^31 by dsimp only [z]; ring]
  exact Nat.mul_le_mul_left Q htotal

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalPrepareCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram



/-- Projecting a single precomputed header and a single table is a linear cost, independent
of the subsequent local table-printing time. -/
theorem itemPacket_measured :
    Procedure.Measured (fun x => (prodCode blockDataCode (prodCode Nat.bits Typed.factor) x).length) 1 itemPacket id :=
  Procedure.Measured.of_degree _ 1 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring));
            let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring)))); let zc := (@_root_.Prod.{0, 0} Nat); let zd := (@zc (@zc Nat)); let ze := (@zc (@zd)); let zf := (@_root_.Prod.{0, 0} (@zd) (@ze)); let zg := (@_root_.Prod.{0, 0} (@zf));
            let zh := (@_root_.List.{0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Factor)); let zi := (@zc (@zh)); let zj := (@zg (@zi)); let zk := (@zc (@_root_.OAI.Computability.BorderVNP.CellSparse.Factor)); let zl := (@_root_.Prod.{0, 0} (@zj) (@zk)); let zm := (@dc8 (@zl)); let zn := (@_root_.Prod.{0, 0} (@zl));
            let zo := (@zn (@zl)); let zp := (@dc46 Nat); let zq := (@zp (@_root_.OAI.Computability.BorderVNP.CellSparse.Factor) Nat.bits (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.factor)); let zr := (@dc46 (@zj) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode) (@zq));
            let zs := (@dc46 (@zl)); let zt := (@zs (@zl) (@zr) (@zr)); let zu := (@zm (@zo) (@zr) (@zt) ((@(fun («a» : (@zl)) => (@_root_.Prod.mk.{0, 0} (@zl) (@zl) (@«a») (@«a»)))) :) (@dc14 (@zl) (@zr)));
            let zv := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zw := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring));
            let zx := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring)));
            let zy := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zw) (@zx)) Nat ((@(fun (_pt_v2 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zw) (@zx)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zz := (@_root_.OfNat.ofNat.{0} Nat);
            let zA := (@zz (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4))); let zB := (@zy (@zA)); let zC := (@zv (@zB)); let zD := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zE := (@zb (@zD)); let zF := (@zE (@zu)); let zG := (@zC (@zF)); let zH := (@zz (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2)));
            let zI := (@zy (@zH)); let zJ := (@zb (@zG) (@zI)); let zK := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zL := (@dc8 (@zo)); let zM := (@zg (@zk)); let zN := (@dc46 (@zf));
            let zO := (@dc46 (@zd) (@ze) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.fieldsCode)); let zP := (@zN (@zk) (@zO) (@zq)); let zQ := (@_root_.Prod.mk.{0, 0} (@zf)); let zR := (@_root_.Prod.fst.{0, 0} (@zf) (@zi));
            let zS := (@_root_.Prod.fst.{0, 0} (@zj) (@zk)); let zT := (@_root_.Function.comp.{1, 1, 1} (@zl) (@zj) (@zf) (@zR) (@zS)); let zU := (@_root_.Prod.fst.{0, 0} (@zl)); let zV := (@zU (@zl)); let zW := (@_root_.Prod.snd.{0, 0} (@zj) (@zk)); let zX := (@_root_.Prod.snd.{0, 0} (@zl)); let zY := (@zX (@zl));
            let zZ := (@zp (@zh) Nat.bits (@dc43 (@_root_.OAI.Computability.BorderVNP.CellSparse.Factor) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.factor))); let zba := (@zN (@zi) (@zO) (@zZ)); let zbb := (@dc15 (@zf) (@zi) (@zO) (@zZ));
            let zbc := (@dc15 (@zj) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode) (@zq)); let zbd := (@dc12 (@zl) (@zj) (@zf) (@zr) (@zba) (@zO) (@zS) (@zR) (@zbb) (@zbc)); let zbe := (@dc35 (@zj) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode) (@zq));
            let zbf := (@zL (@zM) (@zt) (@zP) ((@(fun («x» : (@zo)) => (@zQ (@zk) (@zT (@zV (@«x»))) (@zW (@zY (@«x»)))))) :) (@dc33 (@zl) (@zf) (@zl) (@zr) (@zO) (@zr) (@zT) (@zk) (@zq) (@zW) (@zbd) (@zbe))); let zbg := (@zz (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zbh := (@zz (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14)));
            let zbi := (@zy (@zbh)); let zbj := (@zv (@zbi) (@zD)); let zbk := (@dc0 (@zbj)); let zbl := (@zz (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbm := (@zy (@zbl)); let zbn := (@zz (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0))); let zbo := (@dc3 (@zbi) (@zD) (@zbn) (@zbg) (@dc1 (@zbh)) (@dc5)); let zbp := (@dc1 (@zbl));
            let zbq := (@zbk (@zbm) (@zbg) (@zbn) (@zbo) (@zbp)); let zbr := (@dc3 (@zB)); let zbs := (@dc1 (@zA)); let zbt := (@dc0 (@zD)); let zbu := (@zbt (@zu) (@zbg) (@zbg) (@dc5) (@zbq)); let zbv := (@dc1 (@zH)); let zbw := (@_root_.Prod.{0, 0} (@zk)); let zbx := (@zbw (@zf)); let zby := (@dc46 (@zk));
            let zbz := (@zby (@zf) (@zq) (@zO)); let zbA := (@_root_.Function.comp.{1, 1, 1} (@zo)); let zbB := (@zn (@zf)); let zbC := (@(fun (_pt_v4 : (@zbB)) => (@_root_.Prod.mk.{0, 0} (@zk) (@zf) (@zW (@zU (@zf) (@_pt_v4))) (@zX (@zf) (@_pt_v4))))); let zbD := (@zg (@zl)); let zbE := (@_root_.Prod.swap.{0, 0} (@zf) (@zl));
            let zbF := (@(fun (_pt_v5 : (@zo)) => (@zQ (@zl) (@zT (@zV (@_pt_v5))) (@zY (@_pt_v5))))); let zbG := (@zbA (@zbD) (@zbB) (@zbE) ((@zbF) :)); let zbH := (@dc12 (@zo)); let zbI := (@zs (@zf) (@zr) (@zO)); let zbJ := (@dc20 (@zl)); let zbK := (@zbJ (@zk) (@zf) (@zr) (@zq) (@zW) (@zbe) (@zO)); let zbL := (@zN (@zl) (@zO) (@zr));
            let zbM := (@dc38 (@zf) (@zl) (@zO) (@zr)); let zbN := (@zbJ (@zf) (@zl) (@zr) (@zO) (@zT) (@zbd) (@zr)); let zbO := (@zbH (@zbD) (@zbB) (@zt) (@zbL) (@zbI) ((@zbF) :) (@zbE) (@zbM) (@zbN));
            let zbP := (@zL (@zbx) (@zt) (@zbz) (@zbA (@zbB) (@zbx) ((@zbC) :) (@zbG)) (@zbH (@zbB) (@zbx) (@zt) (@zbI) (@zbz) (@zbG) ((@zbC) :) (@zbK) (@zbO))); let zbQ := (@zE (@zbP)); let zbR := (@zC (@zbQ)); let zbS := (@zb (@zbR) (@zI));
            let zbT := (@dc8 (@zbx) (@zM) (@zbz) (@zP) (@_root_.Prod.swap.{0, 0} (@zk) (@zf)) (@dc38 (@zk) (@zf) (@zq) (@zO))); let zbU := (@zL (@zbB) (@zt) (@zbI) (@zbG) (@zbO)); let zbV := (@zE (@zbU)); let zbW := (@zC (@zbV)); let zbX := (@zb (@zbW) (@zI)); let zbY := (@dc8 (@zbB) (@zbx) (@zbI) (@zbz) ((@zbC) :) (@zbK));
            let zbZ := (@zL (@zbD) (@zt) (@zbL) ((@zbF) :) (@zbN)); let zca := (@zE (@zbZ)); let zcb := (@zC (@zca)); let zcc := (@zb (@zcb) (@zI)); let zcd := (@dc8 (@zbD) (@zbB) (@zbL) (@zbI) (@zbE) (@zbM)); let zce := (@zb (@zbj)); let zcf := (@zv (@zbm)); let zcg := (@zm (@zf) (@zr) (@zO) (@zT) (@zbd)); let zch := (@zcf (@zcg));
            let zci := (@zz (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zcj := (@zy (@zci)); let zck := (@dc3 (@zbm)); let zcl := (@zm (@zj) (@zr) (@zba) (@zS) (@zbc)); let zcm := (@zE (@zcl)); let zcn := (@zC (@zcm)); let zco := (@zb (@zcn) (@zI)); let zcp := (@dc8 (@zj) (@zf) (@zba) (@zO) (@zR) (@zbb));
            let zcq := (@zz (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zcr := (@zy (@zcq)); let zcs := (@dc0 (@zv (@zcr) (@zD))); let zct := (@dc1 (@zcq)); let zcu := (@dc3 (@zcr) (@zD) (@zbn) (@zbg) (@zct) (@dc5)); let zcv := (@zcs (@zcr) (@zbg) (@zbn) (@zcu) (@zct)); let zcw := (@zbt (@zcl) (@zbg) (@zbg) (@dc5) (@zcv));
            let zcx := (@dc1 (@zci));
            let zcy := (@dc0 (@zce (@zch)) (@zcj) (@zbg) (@zbn) (@zbk (@zch) (@zbg) (@zbg) (@zbo) (@zck (@zcg) (@zbn) (@zbg) (@zbp) (@dc0 (@zb (@zcl) (@zco)) (@zK (@zcp) (@zcm)) (@zbg) (@zbg) (@dc0 (@zcl) (@zco) (@zbg) (@zbg) (@zcv) (@dc0 (@zcn) (@zI) (@zbg) (@zbn) (@zbr (@zcm) (@zbn) (@zbg) (@zbs) (@zcw)) (@zbv))) (@dc2 (@zcp) (@zcm) (@zbg) (@zbg) (@zcv) (@zcw))))) (@zcx));
            let zcz := (@zbt (@zbZ) (@zbg) (@zbg) (@dc5) (@zcy)); let zcA := (@zcs (@zcj) (@zbg) (@zbn) (@zcu) (@zcx));
            let zcB := (@dc0 (@zb (@zbZ) (@zcc)) (@zK (@zcd) (@zca)) (@zbg) (@zbg) (@dc0 (@zbZ) (@zcc) (@zbg) (@zbg) (@zcy) (@dc0 (@zcb) (@zI) (@zbg) (@zbn) (@zbr (@zca) (@zbn) (@zbg) (@zbs) (@zcz)) (@zbv))) (@dc2 (@zcd) (@zca) (@zbg) (@zbg) (@zcA) (@zcz))); let zcC := (@zbt (@zbU) (@zbg) (@zbg) (@dc5) (@zcB));
            let zcD := (@zm (@zk) (@zr) (@zq) (@zW) (@zbe)); let zcE := (@zcf (@zcD)); let zcF := (@zbw (@zj)); let zcG := (@zby (@zj) (@zq) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode));
            let zcH := (@zm (@zcF) (@zr) (@zcG) (@_root_.Prod.swap.{0, 0} (@zj) (@zk)) (@dc38 (@zj) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode) (@zq))); let zcI := (@zE (@zcH)); let zcJ := (@zC (@zcI)); let zcK := (@zb (@zcJ) (@zI));
            let zcL := (@dc8 (@zcF) (@zk) (@zcG) (@zq) (@_root_.Prod.fst.{0, 0} (@zk) (@zj)) (@dc15 (@zk) (@zj) (@zq) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.blockDataCode))); let zcM := (@zbt (@zcH) (@zbg) (@zbg) (@dc5) (@zcA));
            let zcN := (@dc0 (@zb (@zbU) (@zbX)) (@zK (@zbY) (@zbV)) (@zbg) (@zbg) (@dc0 (@zbU) (@zbX) (@zbg) (@zbg) (@zcB) (@dc0 (@zbW) (@zI) (@zbg) (@zbn) (@zbr (@zbV) (@zbn) (@zbg) (@zbs) (@zcC)) (@zbv))) (@dc2 (@zbY) (@zbV) (@zbg) (@zbg) (@dc0 (@zce (@zcE)) (@zcj) (@zbg) (@zbn) (@zbk (@zcE) (@zbg) (@zbg) (@zbo) (@zck (@zcD) (@zbn) (@zbg) (@zbp) (@dc0 (@zb (@zcH) (@zcK)) (@zK (@zcL) (@zcI)) (@zbg) (@zbg) (@dc0 (@zcH) (@zcK) (@zbg) (@zbg) (@zcA) (@dc0 (@zcJ) (@zI) (@zbg) (@zbn) (@zbr (@zcI) (@zbn) (@zbg) (@zbs) (@zcM)) (@zbv))) (@dc2 (@zcL) (@zcI) (@zbg) (@zbg) (@zcv) (@zcM))))) (@zcx)) (@zcC)));
            let zcO := (@zbt (@zbP) (@zbg) (@zbg) (@dc5) (@zcN));
            (@dc0 (@zb (@zu) (@zJ)) (@zK (@zbf) (@zF)) (@zbg) (@zbg) (@dc0 (@zu) (@zJ) (@zbg) (@zbg) (@zbq) (@dc0 (@zG) (@zI) (@zbg) (@zbn) (@zbr (@zF) (@zbn) (@zbg) (@zbs) (@zbu)) (@zbv))) (@dc2 (@zbf) (@zF) (@zbg) (@zbg) (@dc0 (@zb (@zbP) (@zbS)) (@zK (@zbT) (@zbQ)) (@zbg) (@zbg) (@dc0 (@zbP) (@zbS) (@zbg) (@zbg) (@zcN) (@dc0 (@zbR) (@zI) (@zbg) (@zbn) (@zbr (@zbQ) (@zbn) (@zbg) (@zbs) (@zcO)) (@zbv))) (@dc2 (@zbT) (@zbQ) (@zbg) (@zbg) (@zcA) (@zcO))) (@zbu))))))) (H := 1) (by simp)

/-- Materializing the block header retains one copy of the factor list. The binary factor
count consumes at most the length of that list's encoding. -/
theorem prepare_length (b : BlockArg) :
    (blockDataCode (prepare b)).length+1 ≤ 8*((blockArgCode b).length+1) := by
  have h : b.2.2.factors.length.bits.length ≤ b.2.2.factors.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have count := h.trans (list_length_le_code Typed.factor b.2.2.factors)
  simp only [blockDataCode,blockArgCode,prepare,fieldsCode,blockCode,prodCode,pairBits_length]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalBlockCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

private theorem fields_read (x : BlockData) : copiesP.meter x ≤ 4000*((blockDataCode x).length+1) ∧
    factorsP.meter x ≤ 4000*((blockDataCode x).length+1) := by
  have h := Procedure.meter_second ctxCode tailCode x
  have c := Procedure.meter_first Nat.bits (listCode Typed.factor) x.2
  have f := Procedure.meter_second Nat.bits (listCode Typed.factor) x.2
  have hc := Procedure.meter_comp (Procedure.first Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  have hf := Procedure.meter_comp (Procedure.second Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  change copiesP.meter x ≤ 6*(_+(Procedure.first Nat.bits (listCode Typed.factor)).meter x.2) at hc
  change factorsP.meter x ≤ 6*(_+(Procedure.second Nat.bits (listCode Typed.factor)).meter x.2) at hf
  change _ ≤ 300*((blockDataCode x).length+1) at h
  have hw : (tailCode x.2).length ≤ (blockDataCode x).length := by
    simp only [blockDataCode,tailCode,prodCode,pairBits_length]; omega
  change _ ≤ 10*((tailCode x.2).length+1) at c
  change _ ≤ 300*((tailCode x.2).length+1) at f
  omega

set_option maxHeartbeats 2400000 in
/-- A prepared block costs one indexed traversal of its one-copy factor list.
The separate input-sensitive local printer bound is required only for the factors
actually present at their real ordinals. -/
theorem blockPrinter_meter (mode : Pass) : ∃ K : ℕ, ∀ (x : BlockData) (P : ℕ),
    (∀ i : Fin x.2.2.length, (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt)) ≤ P) →
    (blockPrinter mode).meter x ≤ K*(x.2.2.length+1)*((blockDataCode x).length+1)^9*(P+1)^2 := by
  obtain ⟨I,item⟩ := itemPacket_measured
  obtain ⟨M,seqBound⟩ := meter_sequenceMapIdx blockDataCode Typed.factor (Factor.truth [] [])
  let row := (printer mode).comp itemPacket
  let tree := fun (b : BlockData) (j : ℕ) (f : Factor) => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)
  let cmds := sequenceMapIdx (f:=tree) (.truth [] []) factorsP row
  let overhead := 48*I+4^9+4043
  let hdr := 10^19*(4001+layoutSize (.lit 0))
  refine ⟨10^20*(hdr+M*overhead+1),?_⟩
  intro x P hP
  let S := (blockDataCode x).length+1
  let N := x.2.2.length
  let D := S^9*(P+1)^2
  let Z := (N+1)*D
  let R := prodCode blockDataCode (listCode Typed.factor)
  have hs : 0 < S := Nat.zero_lt_succ _
  have hlist : (listCode Typed.factor x.2.2).length+1 ≤ S := by
    simp only [S,blockDataCode,prodCode,pairBits_length]; omega
  have hn : N+1 ≤ S := by have := list_length_le_code Typed.factor x.2.2; dsimp [N]; omega
  have hraw : (R (x,x.2.2)).length+1 ≤ 4*S := by
    change (pairBits (blockDataCode x) (listCode Typed.factor x.2.2)).length+1 ≤ _
    rw [pairBits_length]
    dsimp only [S] at hlist ⊢; omega
  have hw (i : Fin x.2.2.length) :
      (prodCode blockDataCode (prodCode Nat.bits Typed.factor) (x,i.val,(x.2.2[i.val]'i.isLt))).length+1 ≤ 8*S := by
    have hb : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := code_le_of_mem Typed.factor (List.getElem_mem (l:=x.2.2) i.isLt)
    have hi := i.isLt
    change (pairBits (blockDataCode x) (pairBits i.val.bits (Typed.factor (x.2.2[i.val]'i.isLt)))).length+1 ≤ _
    rw [pairBits_length,pairBits_length]
    dsimp only [S] at hn hlist ⊢; omega
  let C := 6*(8*I*S+P)
  have rcost (i : Fin x.2.2.length) : row.cost (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ C := by
    have it := (item (x,i.val,(x.2.2[i.val]'i.isLt))).trans (by
      simpa only [pow_one] using Nat.mul_le_mul_left I (hw i))
    have hp := hP i
    have hm := Procedure.meter_comp (printer mode) itemPacket (x,i.val,(x.2.2[i.val]'i.isLt))
    change row.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ 6*(itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt))+
      (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt))) at hm
    change itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ I*(8*S) at it
    apply (Procedure.cost_le_meter ..).trans hm |>.trans
    rw [show C=6*(I*(8*S)+P) by dsimp [C]; ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add it hp)
  have rout (i : Fin x.2.2.length) : (serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length ≤ P := by
    have h := Procedure.words_le_meter (printer mode) (x.1,i.val,(x.2.2[i.val]'i.isLt))
    change _+(serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length+1 ≤ _ at h
    have := hP i
    omega
  have seq := seqBound (f:=tree) factorsP row x rout rcost
  change cmds.meter x ≤ M*(factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+
    (Procedure.tabSpan R N (x,x.2.2) P)^2+1)) at seq
  have sD : S ≤ D := (show S ≤ S^9 from by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _))
  have powD : S^9 ≤ D := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _)
  have pD : P+1 ≤ D := (show P+1 ≤ (P+1)^2 from by simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos P) (show 1 ≤ 2 by decide))).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hs _))
  have hC : C ≤ (48*I+6)*D := by
    have hi := Nat.mul_le_mul_left I sD
    dsimp [C]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  have hR : ((R (x,x.2.2)).length+1)^9 ≤ 4^9*D := by
    have h := Nat.pow_le_pow_left hraw 9
    rw [Nat.mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ powD)
  have hS : Procedure.tabSpan R N (x,x.2.2) P ≤ 6*(S*(P+1)) := by
    have hmul := Nat.mul_le_mul_right (P+1) hn
    have hle : S ≤ S*(P+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    unfold Procedure.tabSpan; omega
  have hS2 : (Procedure.tabSpan R N (x,x.2.2) P)^2 ≤ 36*D := by
    calc _ ≤ (6*(S*(P+1)))^2 := Nat.pow_le_pow_left hS 2
         _ = 36*(S^2*(P+1)^2) := by ring
         _ ≤ 36*D := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide)))
  have dpos : 1 ≤ D := hs.trans_le sD
  have dZ : D ≤ Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hx := fields_read x
  have hv : C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1
      ≤ (48*I+4^9+43)*D := by
    simp only [Nat.add_mul] at hC ⊢
    norm_num at hR ⊢
    omega
  have hsum := Nat.mul_le_mul_left (N+1) hv
  rw [Nat.mul_left_comm (N+1) (48*I+4^9+43) D] at hsum
  change _ ≤ (48*I+4^9+43)*Z at hsum
  have hf : factorsP.meter x ≤ 4000*Z := hx.2.trans (Nat.mul_le_mul_left _ (sD.trans dZ))
  have hv' : factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1)
      ≤ overhead*Z := by dsimp [overhead]; simp only [Nat.add_mul] at hsum ⊢; omega
  have hc := seq.trans (Nat.mul_le_mul_left M hv')
  have hl := meter_litAddr copiesP x
  have cp := hx.1.trans (Nat.mul_le_mul_left 4000 (sD.trans dZ))
  have hhdr : addrMeter (litAddr copiesP) x ≤ hdr*Z := by
    have hsmall := Nat.le_mul_of_pos_right (layoutSize (.lit 0)) (dpos.trans dZ)
    dsimp [hdr]
    simp only [Nat.mul_assoc,Nat.add_mul]
    omega
  have hloop := meter_loopStmt (litAddr copiesP) cmds x
  change (blockPrinter mode).meter x ≤ 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) at hloop
  apply hloop.trans
  have hb : addrMeter (litAddr copiesP) x+cmds.meter x+1 ≤ (hdr+M*overhead+1)*Z := by
    rw [← Nat.mul_assoc] at hc
    simp only [Nat.add_mul,Nat.one_mul]; omega
  calc 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) ≤ 10^20*((hdr+M*overhead+1)*Z) := Nat.mul_le_mul_left _ hb
       _ = _ := by dsimp [Z,D,N,S]; ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

/-- A resolved box contains an original stored factor list, or the default empty list. -/
theorem resolved_factors_source (D : Directory) (b : BoxBlock) (hb : b ∈ D.blocks) :
    b.factors = [] ∨ b.factors ∈ D.boxes := by
  obtain ⟨r,_,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    by_cases hi : id < D.boxes.length
    · right
      simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    · left
      simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

/-- Fixed dimensions of all stored factor tables transfer to every actual private visit. -/
theorem resolved_tableBound (D : Directory) {T : ℕ}
    (ht : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) (b : BoxBlock) (hb : b ∈ D.blocks)
    (f : Factor) (hf : f ∈ b.factors) : f.TableBound T := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he] at hf
  · exact ht _ hs _ hf

/-- Every resolved one-copy list retains its bounded original count. -/
theorem resolved_factor_count (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.factors.length ≤ U := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he]
  · exact (h.boxes _ hs).1

/-- The cumulative start of any prefix uses at most the cube of the raw scalar bound. -/
theorem resolved_prefix_le (D : Directory) {p U : ℕ} (h : RawFields D p U) (i : ℕ) :
    ((D.blocks.take i).map fun b => b.copies*b.factors.length).sum ≤ U^3 := by
  have len : (D.blocks.take i).length ≤ U := calc
    _ ≤ D.blocks.length := by simp only [List.length_take]; exact min_le_right ..
    _ ≤ D.records.length := List.length_filterMap_le ..
    _ ≤ U := h.lengths.2.1
  have hsum := List.sum_le_sum (l := D.blocks.take i) (g := Function.const _ (U*U)) (fun b hb =>
    Nat.mul_le_mul (resolved_fields D h b (List.mem_of_mem_take hb)).2.1
      (resolved_factor_count D h b (List.mem_of_mem_take hb)))
  simp only [List.map_const,List.sum_replicate,nsmul_eq_mul] at hsum
  exact hsum.trans ((Nat.mul_le_mul_right (U*U) len).trans_eq (by ring))

private theorem factorFields_mono {f : Factor} {U V : ℕ} (h : FactorFields f U) (hu : U ≤ V) : FactorFields f V := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,_⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,trivial⟩
  | gadget ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,hi⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,fun r hm => (hi r hm).trans hu⟩
  | unary w q =>
    obtain ⟨⟨_,hw,hb,hc,hl⟩,_⟩ := h
    exact ⟨⟨trivial,hw.trans hu,hb.trans hu,hc.trans hu,hl.trans hu⟩,trivial⟩

namespace Local

/-- Scalar and table fields of each actual local row. The raw fields and computed
sweep parameters share a polynomial upper bound `V`, but can have different maxima. -/
theorem visit_fields (D : Directory) (params : Params) {p U V : ℕ} (h : RawFields D p U)
    (hu : U ≤ V) (hp : ParamsBound params V) (i : Fin D.blocks.length)
    (k : Fin D.blocks[i].factors.length) :
    let b := visit (params,D) i D.blocks[i]
    let x : Input := ((prepare b).1,k.val,D.blocks[i].factors[k])
    ScalarFields x ((V+1)^3) ∧ FactorFields x.2.2 ((V+1)^3) := by
  have hb : D.blocks[i] ∈ D.blocks := List.getElem_mem ..
  have hw := resolved_fields D h D.blocks[i] hb
  have hn := resolved_factor_count D h D.blocks[i] hb
  have hstart := (resolved_prefix_le D h i).trans (Nat.pow_le_pow_left (hu.trans (Nat.le_succ _)) 3)
  have hV : V ≤ (V+1)^3 := (Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)
  have hU := hu.trans hV
  obtain ⟨h₁,h₂,h₃⟩ := hp
  exact ⟨⟨h₁.trans hV,h₂.trans hV,h₃.trans hV,hstart,hw.1.trans hU,hw.2.2.1.trans hU,
      hn.trans hU,k.isLt.le.trans (hn.trans hU)⟩,
    factorFields_mono (hw.2.2.2 _ (List.getElem_mem ..)) hU⟩

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxSpanWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

/-- The independently prepared parameters and the raw field bound are covered by the joint maximum. -/
theorem visitMax_bounds (U : ℕ) (x : Params) : U ≤ visitMax U x ∧ ParamsBound x (visitMax U x) := by
  unfold visitMax ParamsBound
  omega

/-- Cubing the joint field maximum to cover every cumulative occurrence ordinal
still requires only linearly many binary digits. -/
theorem visitMax_cube_width {U W : ℕ} {x : Params} (hu : U.size+1 ≤ W) (hp : ParamsWidth x W) :
    ((visitMax U x+1)^3).size+1 ≤ 3*W+2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hmax : visitMax U x < 2^W := max_lt (Nat.size_le.mp (by omega)) (max_lt
    (Nat.size_le.mp (by omega)) (max_lt (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))))
  have hpow := Nat.size_le_size (Nat.pow_le_pow_left (show visitMax U x+1 ≤ 2^W by omega) 3)
  rw [← pow_mul,Nat.size_pow] at hpow
  omega

/-- The complete source and resolved sweep span only depend on the widths of the
prepared parameters and of the raw fields. -/
theorem sweepSpan_static_width (D : Directory) (p : ℕ) (params : Params) {A M U W : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U.size+1 ≤ W) (hp : ParamsWidth params W) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(M+1)^2*W := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hP : (paramsCode params).length+1 ≤ 8*W := by
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  have hw : W ≤ (M+1)^2*W := Nat.le_mul_of_pos_left _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*W+(300*(8*A+4)+8*A)*(M+1)^2*W := by omega
       _ ≤ 8*((M+1)^2*W)+(300*(8*A+4)+8*A)*(M+1)^2*W := by gcongr
       _ = _ := by ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFragmentCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Complete actual cost of preparing and printing a block. The bound on child calls is
separate from the encoded size, so directory traversal is never substituted into the clock
of a per-factor table printer. -/
theorem fragment_meter (mode : Pass) : ∃ K : ℕ, ∀ (b : BlockArg) (P : ℕ),
    (∀ i, (printer mode).meter (factorAt b i) ≤ P) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 := by
  obtain ⟨K₁,prep⟩ := prepareBlock_measured
  obtain ⟨K₂,print⟩ := blockPrinter_meter mode
  refine ⟨6*(K₁+K₂*8^9),fun b P child => ?_⟩
  let n := b.2.2.factors.length+1
  let S := (blockArgCode b).length+1
  let F := P+1
  have hc := print (prepare b) P child
  have hp := prep b
  change prepareBlock.meter b ≤ K₁*S^4 at hp
  change (blockPrinter mode).meter (prepare b) ≤ K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 at hc
  have hl := Nat.pow_le_pow_left (prepare_length b) 9
  change ((blockDataCode (prepare b)).length+1)^9 ≤ (8*S)^9 at hl
  have hs : S^4 ≤ S^9 := Nat.pow_le_pow_right (by dsimp [S]; omega) (by decide)
  have hpad : S^9 ≤ n*S^9*F^2 := by
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hF : 1 ≤ F^2 := Nat.one_le_pow _ _ (by dsimp [F]; omega)
    simpa only [Nat.one_mul,Nat.mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul_right (S^9) hn) hF)
  have a : prepareBlock.meter b ≤ K₁*(n*S^9*F^2) :=
    hp.trans (Nat.mul_le_mul_left _ (hs.trans hpad))
  have c : (blockPrinter mode).meter (prepare b) ≤ (K₂*8^9)*(n*S^9*F^2) := by
    apply hc.trans
    calc K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 ≤ K₂*n*(8*S)^9*F^2 := by gcongr
         _ = _ := by ring
  unfold fragment
  rw [Procedure.meter_congrFun]
  apply (Procedure.meter_comp _ _ b).trans
  calc 6*(prepareBlock.meter b+(blockPrinter mode).meter (prepare b)) ≤
        6*(K₁*(n*S^9*F^2)+(K₂*8^9)*(n*S^9*F^2)) := Nat.mul_le_mul_left _ (Nat.add_le_add a c)
       _ = _ := by dsimp [n,S,F]; ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- The uniform native clock for the complete compact sweep requires only a bound on
its individual fixed site-printer calls. No field or copied occurrence is expanded by
the compiler's directory traversal. -/
theorem sweepPrinter_rows_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ (i : Fin x.2.blocks.length) (k : Fin x.2.blocks[i].factors.length),
        (printer mode).meter (factorAt (visit x i x.2.blocks[i]) k) ≤ P) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^4*(sweepSpan x+1)^31 := by
  obtain ⟨F,frag⟩ := fragment_meter mode
  obtain ⟨S,sweep⟩ := sweepPrinter_meter mode
  let V := F*5^9
  refine ⟨S*(V+1)^2,fun x P hp => ?_⟩
  let t := sweepSpan x+1
  let H := V*(P+1)^2
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have child (i : Fin x.2.blocks.length) :
      (fragment mode).meter (visit x i x.2.blocks[i]) ≤ H*t^14 := by
    let b := x.2.blocks[i]
    have hb : b ∈ x.2.blocks := List.getElem_mem ..
    have hi := list_length_le_code Typed.factor b.factors
    have hw := code_le_of_mem blockCode hb
    have hn : b.factors.length+1 ≤ t := by
      dsimp only [t,sweepSpan,blockSpan]
      simp only [blockCode,prodCode,pairBits_length] at hw
      omega
    have ha := visit_arg_size x i b hb
    have hc := frag (visit x i b) P (hp i)
    change (fragment mode).meter (visit x i b) ≤
      F*(b.factors.length+1)*((blockArgCode (visit x i b)).length+1)^9*(P+1)^2 at hc
    calc (fragment mode).meter (visit x i b) ≤ _ := hc
      _ ≤ F*t*(5*t)^9*(P+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left F hn) (Nat.pow_le_pow_left ha 9))
      _ = H*t^10 := by dsimp only [H,V]; ring
      _ ≤ H*t^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
  have hb := sweep x H child
  have hz : 1 ≤ (P+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbig : H+1 ≤ (V+1)*(P+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [H]
    omega
  have hm := Nat.mul_le_mul_right (t^31) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hbig 2))
  calc (sweepPrinter mode).meter x ≤ S*(H+1)^2*t^31 := hb
    _ ≤ S*((V+1)*(P+1)^2)^2*t^31 := hm
    _ = _ := by simp only [Nat.mul_pow,← pow_mul,Nat.mul_assoc,t]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepStatic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

set_option maxHeartbeats 1200000 in
private theorem sweep_product (a b s x L j d : ℕ) :
    a*(b*L^(j*d))^4*(s*x^2*L^j)^31 = a*b^4*s^31*x^62*L^(j*d*4+j*31) := by
  rw [mul_pow,mul_pow,mul_pow,pow_add]
  simp only [← pow_mul,Nat.reduceMul]
  ring

set_option maxHeartbeats 1200000 in
/-- The complete physical sweep handles arbitrary global identifier values when their
binary widths fit the supplied scale. All constants precede the directory and the order. -/
theorem reductionHelper05dec4bb3e07 (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      ParamsWidth params (B*L^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*L^e := by
  obtain ⟨F,d,hF⟩ := printer_meter_fields_width mode T
  obtain ⟨K,hK⟩ := sweepPrinter_rows_meter mode
  let Q := F*(3*B+2)^d
  let S := (300*(8*A+4)+8*A+8)*(B+1)
  refine ⟨(K+1)*(Q+1)^4*S^31,j*d*4+j*31+1,by dsimp [S]; positivity,by omega,?_⟩
  intro params D p M U L hL hs hstore hraw hu hp ht
  let V := visitMax U params
  let X := M+1
  have hOne : 1 ≤ L^j := Nat.one_le_pow _ _ hL
  have hwidth := visitMax_cube_width hu hp
  have hw : ((V+1)^3).size+1 ≤ (3*B+2)*L^j := by
    change ((V+1)^3).size+1 ≤ 3*(B*L^j)+2 at hwidth
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have row (i : Fin D.blocks.length) (k : Fin (D.blocks[i.val]'i.isLt).factors.length) :
      (printer mode).meter (factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k) ≤ Q*L^(j*d) := by
    let x := factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k
    have hh := visitMax_bounds U params
    have hfields := visit_fields D params hraw hh.1 hh.2 i k
    have hm := hF x ((V+1)^3) hfields.1 hfields.2
      (resolved_tableBound D ht _ (List.getElem_mem ..) _ (List.getElem_mem ..))
    apply hm.trans ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left hw d)).trans_eq ?_)
    simp only [Q,Nat.mul_pow,← pow_mul,Nat.mul_assoc]
  have hrun := hK (params,D) (Q*L^(j*d)) row
  have hsize := sweepSpan_static_width D p params hs hstore hraw hu hp
  have hspan : sweepSpan (params,D)+1 ≤ S*X^2*L^j := by
    apply hsize.trans
    calc (300*(8*A+4)+8*A+8)*(M+1)^2*(B*L^j) =
           (300*(8*A+4)+8*A+8)*B*X^2*L^j := by dsimp [X]; ring
         _ ≤ S*X^2*L^j := by dsimp only [S]; gcongr; omega
  have hR : 1 ≤ L^(j*d) := Nat.one_le_pow _ _ hL
  have hchild : Q*L^(j*d)+1 ≤ (Q+1)*L^(j*d) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hchild 4))
    (Nat.pow_le_pow_left hspan 31)
  calc (sweepPrinter mode).meter (params,D) ≤ _ := hrun
       _ ≤ _ := h
       _ = (K+1)*(Q+1)^4*S^31*(M+1)^62*L^(j*d*4+j*31) := sweep_product ..
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.CellSparse
open OAI.Computability.BorderVNP.CellSparse.Packet
open OAI.Computability.BorderVNP.CellSparse.Packet.Emit
open OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local
set_option maxHeartbeats 1200000 in
theorem solution (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      ParamsWidth params (B*L^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*L^e := by
  first
  | exact @OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.reductionHelper05dec4bb3e07
  | apply OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.reductionHelper05dec4bb3e07 <;> assumption
end
