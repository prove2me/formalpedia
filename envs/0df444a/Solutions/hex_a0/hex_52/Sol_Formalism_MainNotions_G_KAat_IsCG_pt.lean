-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.IsCG.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:47.656122+00:00
-- url     : https://prove2.me/submissions/7d4a12bc-ee86-4c24-b82c-e039510b1ba0

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_70.hex_58.Thm_Formalism_L2_G_ptOne_of
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
variable {S} {e : D.what₂.LL →+* G.Kf}
namespace Formalism.MainNotions.G.KAat
namespace IsCG
theorem _root_.solution (H : ∀ β, S.Core e β) {β : S.Ch} {a0 : S.cmpt β} {L : G.P.Tup} {c : C.cls i}
    {γ₀ : GL (Fin (D.R.N i)) D.host.E} (h : IsCG S (S.eC ⟨β, a0⟩) L c γ₀) (hc : S.chOf c = β)
    (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (hx : (S.loc β).IsPt a0 g x.1) :
    ∃ κ : (S.K β).lev.U, x.1 =
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ₀ * ((S.K β).y ⟨c, hc⟩).1 * κ.1 := by
  obtain ⟨β', a0', hc', g', κ₀, ha', hL', hγ, hpt⟩ := h
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (S.eC.injective ha')
  obtain rfl := eq_of_heq hh
  obtain ⟨κ, e1, -⟩ := ptOne_of (S.K β').lev (H β').int (H β').hypP (H β').bad_p a0' L g' g
    ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (bc_mem hγ) ((S.K β').y ⟨c, hc'⟩).2) (U_le κ₀.2)⟩ x hL' hL hpt hx
  refine ⟨κ₀ * κ, ?_⟩
  rw [e1]
  show _ * _ * _ * _ = _ * _ * (κ₀.1 * κ.1)
  group
end IsCG
end Formalism.MainNotions.G.KAat
