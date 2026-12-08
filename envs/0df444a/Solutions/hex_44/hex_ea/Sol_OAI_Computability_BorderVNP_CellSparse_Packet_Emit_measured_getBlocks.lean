-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellSparse.Packet.Emit.measured_getBlocks
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T18:49:42.915044+00:00
-- url     : https://prove2.me/submissions/4f11fbf4-dbea-45ca-ae6d-62f620c0a2a7

import Mathlib
import Theorems.hex_81.hex_8c.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_resolveP_clock_degree
import Theorems.hex_57.hex_4e.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_getRefs_clock_degree
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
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
open OAI.ExactQuantumFactoring.BitStackProgram renaming AddState → dc6
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming boolCode → dc9
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming bound → dc10
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming casesSum → dc11
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming choose → dc12
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming chooseBit → dc13
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming comp → dc14
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming constant → dc18
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming double → dc19
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming doubleOne → dc20
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming duplicate → dc21
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming first → dc22
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming head → dc25
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming identity → dc26
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming inplace → dc27
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming iterate → dc29
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming left → dc31
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming length → dc32
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listHead → dc39
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listTail → dc44
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming listUncons → dc45
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming pair → dc48
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming parallel → dc49
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming reverse → dc53
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming second → dc55
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming shared → dc56
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming swap → dc58
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming tail → dc59
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming unprefix → dc62
open OAI.ExactQuantumFactoring.BitStackProgram renaming binaryValue → dc64
open OAI.ExactQuantumFactoring.BitStackProgram renaming borrowBit → dc66
open OAI.ExactQuantumFactoring.BitStackProgram renaming emptyCode → dc70
open OAI.ExactQuantumFactoring.BitStackProgram renaming listCode → dc71
open OAI.ExactQuantumFactoring.BitStackProgram renaming listView → dc73
open OAI.ExactQuantumFactoring.BitStackProgram renaming prodCode → dc74
open OAI.ExactQuantumFactoring.BitStackProgram renaming subStateCode → dc76
open OAI.ExactQuantumFactoring.BitStackProgram renaming subStep → dc77
open OAI.ExactQuantumFactoring.BitStackProgram renaming sumBit → dc79
open OAI.ExactQuantumFactoring.BitStackProgram renaming sumCode → dc80
open OAI.ExactQuantumFactoring.BitStackProgram renaming unaryCode → dc81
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
theorem measured_listMapWith (d : B) (e : T)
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
  measured_listMapWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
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

private theorem refs_le (rs : List Record) :
    (listCode refCode (rs.flatMap refOf)).length ≤ (recordsCode rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.flatMap_cons,refOf,List.nil_append,List.singleton_append,
      listCode_length_cons,recordsCode] at ih ⊢
    all_goals try omega
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons]
    change 2*(refCode _).length+2+_ ≤ 2*((refCode _).length+1+1+1)+2+_
    omega

/-- Every actual compact lookup is bounded by degree thirty in the original and resolved
word lengths. This includes repeated references to one private box. -/
theorem reductionHelper47e1bb54e910 : Procedure.Measured blockSpan 30 getBlocks id := by
  unfold getBlocks
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (by decide)))) (H := 1)
        (by simp [blockSpan])
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ getRefs_clock_degree (H := 1)
        (by simp [blockSpan])
  · apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=2) (K:=OAI.Computability.BorderVNP.CellSparse.Packet.Emit.resolveP.bound.eval 1*2^9)
    · intro D
      have h := refs_le D.records
      change (prodCode boxesCode (listCode refCode) (D.boxes,D.records.flatMap refOf)).length+
          (listCode blockCode ((D.records.flatMap refOf).map (OAI.Computability.BorderVNP.CellSparse.Packet.Emit.resolve D.boxes))).length+1 ≤ _
      rw [OAI.Computability.BorderVNP.CellSparse.Packet.Emit.blocks_eq]
      simp only [Typed.directory,blockSpan,prodCode,pairBits_length,recordsCode,boxesCode] at h ⊢
      omega
    · intro D b hb
      change b ∈ D.records.flatMap refOf at hb
      have h := code_le_of_mem refCode hb
      have hr := refs_le D.records
      have hlen : (prodCode boxesCode refCode (D.boxes,b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode] at hr ⊢
        simp only [refCode,prodCode,pairBits_length] at h hr
        omega
      have hc := OAI.Computability.BorderVNP.CellSparse.Packet.Emit.resolveP.cost_pow (D.boxes,b) (d:=9) resolveP_clock_degree
      exact hc.trans (by simpa only [Nat.mul_pow,Nat.mul_assoc] using
        Nat.mul_le_mul_left (OAI.Computability.BorderVNP.CellSparse.Packet.Emit.resolveP.bound.eval 1) (Nat.pow_le_pow_left hlen 9))

end CellSparse.Packet.Emit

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
open ExactQuantumFactoring.BitStackProgram
set_option maxRecDepth 35000
set_option maxHeartbeats 5000000
theorem solution : Procedure.Measured blockSpan 30 getBlocks id := by
  first
  | exact @OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper47e1bb54e910
  | apply OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper47e1bb54e910 <;> assumption
end
