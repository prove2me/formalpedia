-- Prove2me | solution 1 for Sensitivity213981Formal.Certificates.Endpoint22ReachChecks149
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T03:57:12.603359+00:00
-- url     : https://prove2.me/submissions/21b947cf-4e0c-481a-a92d-8a167fbf1614

import Definitions.hex_52.hex_67.Def_Sensitivity213981Formal_Contract_Endpoint22ReachChecks149
import Definitions.hex_e2.hex_ca.Def_Sensitivity213981Formal_Endpoint22ReachChecks149
import Definitions.hex_fe.hex_8c.Def_Sensitivity213981Formal_Endpoint22ReachChoices
import Definitions.hex_9b.hex_f5.Def_Sensitivity213981Formal_Endpoint22ReachPlans001
import Definitions.hex_51.hex_0b.Def_Sensitivity213981Formal_Endpoint22ReachPlans005
import Definitions.hex_90.hex_b6.Def_Sensitivity213981Formal_Endpoint22ReachPlans016
import Definitions.hex_0a.hex_36.Def_Sensitivity213981Formal_Endpoint22ReachPlans035
import Definitions.hex_a9.hex_ef.Def_Sensitivity213981Formal_Endpoint22ReachPlans058
import Definitions.hex_3b.hex_28.Def_Sensitivity213981Formal_Endpoint22ReachPlans074
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_65.hex_73.Def_Sensitivity213981Formal_RelaxedReachableSearch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace Sensitivity213981Formal
section
/- Shared suffix bitsets retain every degree completion. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 200000
namespace ThreeBoundRelaxedReachable
open ThreeBoundQ3 ThreeBoundRelaxed ThreeBoundRelaxedCompiled
open ThreeBoundRelaxedPacked (Tree fastKey)





















theorem valid_step (cs : List State) (bits : ℕ) (tail : Plan) (ht : tail.Valid)
    (h : localCheck cs bits tail.bits=true) : (Plan.step cs bits tail).Valid := by
  refine ⟨ht,?_⟩
  intro s hs
  have hh := List.all_eq_true.mp h s hs
  have hh' : decide (0≤ point s)=true ∧
      decide (((tail.bits <<< (point s).toNat) &&& bits)=tail.bits <<< (point s).toNat)=true := by
    simpa only [Bool.and_eq_true] using hh
  exact ⟨of_decide_eq_true hh'.1,of_decide_eq_true hh'.2⟩























theorem frontier_check (tree : Tree) (d : ℕ) (j : Job) :
    (j.frontier d).all (Job.check tree)=j.check tree := by
  induction d generalizing j with
  | zero => simp [Job.frontier]
  | succ d ih =>
      cases j with
      | mk p pre previous remaining =>
          cases p with
          | done => simp [Job.frontier]
          | step cs bits tail =>
              simp only [Job.frontier,Job.check,Plan.run]
              split_ifs with h
              · rw [List.all_flatMap]
                apply congrArg (fun f=>cs.all f)
                funext s
                split_ifs with hp
                · exact ih _
                · rfl
              · rfl

theorem check_of_frontier (tree : Tree) (d : ℕ) (j : Job) (jobs : List Job)
    (he : j.frontier d=jobs) (h : jobs.all (Job.check tree)=true) : j.check tree=true := by
  rw [← he,frontier_check] at h
  exact h















end ThreeBoundRelaxedReachable


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)

theorem valid0 : plan0.Valid := by trivial










































































































































































































































































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)





































































theorem valid131 : plan131.Valid := valid_step _ _ _ valid0 (by decide +kernel)


























































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)





















































































































































































theorem valid571 : plan571.Valid := valid_step _ _ _ valid131 (by decide +kernel)










end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)













































































theorem valid1575 : plan1575.Valid := valid_step _ _ _ valid571 (by decide +kernel)









theorem valid1580 : plan1580.Valid := valid_step _ _ _ valid571 (by decide +kernel)








































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)











theorem valid3366 : plan3366.Valid := valid_step _ _ _ valid1575 (by decide +kernel)

theorem valid3367 : plan3367.Valid := valid_step _ _ _ valid1580 (by decide +kernel)


















































































































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)























































































































theorem valid5628 : plan5628.Valid := valid_step _ _ _ valid3366 (by decide +kernel)

theorem valid5629 : plan5629.Valid := valid_step _ _ _ valid3367 (by decide +kernel)






































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)

























































theorem valid7133 : plan7133.Valid := valid_step _ _ _ valid5628 (by decide +kernel)

theorem valid7134 : plan7134.Valid := valid_step _ _ _ valid5629 (by decide +kernel)




































































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)
open ThreeBoundEndpoint22Packed (tree)
theorem t6_1691choices : plan7133.choices=[9,3,3,7,7,7].map (options 6 4) := by rfl


theorem t6_1691part0 : t6_1691jobs0.all (Job.check tree)=true := by decide +kernel

theorem t6_1691part1 : t6_1691jobs1.all (Job.check tree)=true := by decide +kernel

theorem t6_1691part2 : t6_1691jobs2.all (Job.check tree)=true := by decide +kernel

theorem t6_1691part3 : t6_1691jobs3.all (Job.check tree)=true := by decide +kernel

theorem t6_1691part4 : t6_1691jobs4.all (Job.check tree)=true := by decide +kernel

theorem t6_1691part5 : t6_1691jobs5.all (Job.check tree)=true := by decide +kernel

theorem t6_1691frontier : t6_1691root.frontier 2=t6_1691jobs := by rfl
theorem t6_1691all : t6_1691jobs.all (Job.check tree)=true := by
  simp only [t6_1691jobs,List.all_append,List.all_nil,t6_1691part0,t6_1691part1,t6_1691part2,t6_1691part3,t6_1691part4,t6_1691part5,Bool.and_self]
theorem t6_1691checked : Checked tree [9,3,3,7,7,7] := by
  refine ⟨plan7133,valid7133,t6_1691choices,?_⟩
  exact check_of_frontier tree 2 t6_1691root t6_1691jobs t6_1691frontier t6_1691all
theorem t6_1692choices : plan7134.choices=[9,3,3,10,7,7].map (options 6 4) := by rfl


theorem t6_1692part0 : t6_1692jobs0.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part1 : t6_1692jobs1.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part2 : t6_1692jobs2.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part3 : t6_1692jobs3.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part4 : t6_1692jobs4.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part5 : t6_1692jobs5.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part6 : t6_1692jobs6.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part7 : t6_1692jobs7.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part8 : t6_1692jobs8.all (Job.check tree)=true := by decide +kernel

theorem t6_1692part9 : t6_1692jobs9.all (Job.check tree)=true := by decide +kernel

theorem t6_1692frontier : t6_1692root.frontier 2=t6_1692jobs := by rfl
theorem t6_1692all : t6_1692jobs.all (Job.check tree)=true := by
  simp only [t6_1692jobs,List.all_append,List.all_nil,t6_1692part0,t6_1692part1,t6_1692part2,t6_1692part3,t6_1692part4,t6_1692part5,t6_1692part6,t6_1692part7,t6_1692part8,t6_1692part9,Bool.and_self]
theorem t6_1692checked : Checked tree [9,3,3,10,7,7] := by
  refine ⟨plan7134,valid7134,t6_1692choices,?_⟩
  exact check_of_frontier tree 2 t6_1692root t6_1692jobs t6_1692frontier t6_1692all
end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution : Sensitivity213981Formal.Contracts.Endpoint22ReachChecks149 :=
  ⟨Sensitivity213981Formal.ThreeBoundEndpoint22Reachable.t6_1691checked,
   Sensitivity213981Formal.ThreeBoundEndpoint22Reachable.t6_1692checked⟩
