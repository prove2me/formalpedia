-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.exists_singleton_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:56.801845+00:00
-- url     : https://prove2.me/submissions/f57c8de2-b837-4db9-8861-eb7fa79f3492

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_4e.hex_4e.Thm_Scott1980_Neighborhood_Exercise619_mFun_eq_master
import Theorems.hex_c0.hex_70.Thm_Scott1980_Neighborhood_Exercise619_exists_tok_fixedPoint
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (T : FExpr) (hT : T.RootedConst) :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ (T.obj (singletonSys Γ h)).sys := by
  obtain ⟨Γ, hnil, hfix⟩ := exists_tok_fixedPoint T hT
  have hne : Γ.Nonempty := ⟨[], hnil⟩
  -- `tok(T({Γ})) = Γ` (note `tok` is definitionally `.sys.master`).
  have hmaster : (T.obj (singletonSys Γ hne)).sys.master = Γ :=
    (mFun_eq_master T hne).symm.trans hfix
  refine ⟨Γ, hne, ?_, ?_, ?_⟩
  · -- master_eq: `Γ = tok(T({Γ}))`
    exact hmaster.symm
  · -- sub: the only neighbourhood `Γ` of `{Γ}` is the master of `T({Γ})`
    intro X hX
    have heq : X = (T.obj (singletonSys Γ hne)).sys.master := (hX : X = Γ).trans hmaster.symm
    rw [heq]
    exact (T.obj (singletonSys Γ hne)).sys.master_mem
  · -- inter_closed: trivial, both neighbourhoods are `Γ`
    intro X Y hX hY _
    show X ∩ Y = Γ
    rw [show X = Γ from hX, show Y = Γ from hY, Set.inter_self]
end Scott1980.Neighborhood.Exercise619
