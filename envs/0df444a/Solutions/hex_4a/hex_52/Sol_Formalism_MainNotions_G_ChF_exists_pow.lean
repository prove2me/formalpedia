-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:49.85894+00:00
-- url     : https://prove2.me/submissions/fb19fba4-0569-466e-8cdd-ccd371034d6f

import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
set_option maxHeartbeats 4000000
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution (S : StepIn M i hi G) (β : S.Ch) (cl : {c // S.chOf c = β}) :
    ∃ (b k : ℕ), 0 < k ∧ ∃ (g κ : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      (γ : GL (Fin (D.R.N i)) D.host.E), γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) ∧
      g.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ ∧ κ.1 ∈ (S.K β).lev.U ∧
      (S.K β).y cl ^ (b + k) = g * (S.K β).y cl ^ b * κ := by
  have hfin : Finite (Cls (S.K β).lev) := Finite.of_surjective _ (S.K β).y_bij.2
  obtain ⟨a, b, hab, he⟩ := @Finite.exists_ne_map_eq_of_infinite ℕ (Cls (S.K β).lev) _ hfin
    (fun n : ℕ => (Quotient.mk'' ((S.K β).y cl ^ n) : Cls (S.K β).lev))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  obtain ⟨g, hg, κ, hκ, e⟩ := (DoubleCoset.eq _ _ ((S.K β).y cl ^ a) ((S.K β).y cl ^ b)).1 he
  obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_subgroupOf.1 hg
  refine ⟨a, b - a, by omega, g, κ, γ, hγ, hγe.symm, Subgroup.mem_subgroupOf.1 hκ, ?_⟩
  rw [show a + (b - a) = b by omega]
  exact e
end Formalism.MainNotions.G.ChF
