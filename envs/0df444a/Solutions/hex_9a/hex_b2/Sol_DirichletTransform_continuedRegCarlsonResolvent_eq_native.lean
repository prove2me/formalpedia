-- Prove2me | solution 1 for DirichletTransform.continuedRegCarlsonResolvent_eq_native
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:45:27.509939+00:00
-- url     : https://prove2.me/submissions/32cd049d-729a-445d-99bb-ecf22d899311

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) {b z : ι → ℂ} {s : ℂ}
    (hb : b ∈ mvBetaConvergent) (hs : (s, z) ∈ carlsonResolventDomain) :
    continuedRegCarlsonResolvent n b z s = regCarlsonResolvent n b z s :=
  (exists_joint_regCarlsonResolvent (ι := ι) n).choose_spec.2 (fun i => i.elim s z) hs hb
end DirichletTransform
