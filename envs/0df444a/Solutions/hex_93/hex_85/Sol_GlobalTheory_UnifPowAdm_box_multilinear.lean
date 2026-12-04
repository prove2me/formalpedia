-- Prove2me | solution 1 for GlobalTheory.UnifPowAdm.box_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:30.2316+00:00
-- url     : https://prove2.me/submissions/3f3628df-fc77-4eb1-80f2-59e353b83754

import Mathlib
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_f4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BoxLeOfComp
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_2d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZero
import Definitions.hex_5f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyLinearEquivOfRel
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_UnifPowAdm_res_cstHom
import Theorems.hex_52.hex_07.Thm_GlobalTheory_UnifPowAdm_app_cstHom
import Theorems.hex_0b.hex_09.Thm_GlobalTheory_UnifPowAdm_IsComb_trans
import Theorems.hex_fc.hex_aa.Thm_GlobalTheory_UnifPowAdm_prK_snd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPowAdm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {LG : LB G.left} {LG' : LB G'.left}
namespace GlobalTheory.UnifPowAdm
theorem _root_.solution (hL : LG.IsLB) (pG : IsPowGrp G' G j) (w : LB.Iso LG' (boxLB LG pG.pr)) (k : ℕ)
    {Λ : Type} [Fintype Λ]
    (σ : Λ → LB.Sec (LB.LinComb LG (K := Fin 1) (fun _ => pullback.fst G.hom (jK R)) (fun _ => (k : ℤ))))
    (σ' : (Fin j → Λ) →
      LB.Sec (LB.LinComb LG' (K := Fin 1) (fun _ => pullback.fst G'.hom (jK R)) (fun _ => (k : ℤ))))
    (hσ : ∀ a, IsBoxSecK pG w k (σ' a) (fun i => σ (a i)))
    (s : Fin j → LB.Sec (LB.LinComb LG (K := Fin 1) (fun _ => pullback.fst G.hom (jK R)) (fun _ => (k : ℤ))))
    (s' : LB.Sec (LB.LinComb LG' (K := Fin 1) (fun _ => pullback.fst G'.hom (jK R)) (fun _ => (k : ℤ))))
    (hs : IsBoxSecK pG w k s' s) (c : Fin j → Λ → FractionRing R)
    (hc : ∀ i, IsComb (pullback.snd G.hom (jK R)) (s i) (c i) σ) :
    IsComb (pullback.snd G'.hom (jK R)) s' (fun a => ∏ i, c i (a i)) σ' := by
  classical
  intro jj
  obtain ⟨jL, rfl⟩ : ∃ jL, jj = fun _ => jL := ⟨jj 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  refine fn_ext fun y hy => ?_
  choose jN hN using fun i => exists_chart hL ((pG.pr i).left (pullback.fst G'.hom (jK R) y))
  have hW : (𝟙 (pullback G'.hom (jK R)) : _ ⟶ _) y ∈
      pullback.fst G'.hom (jK R) ⁻¹ᵁ (LB.div (boxLB LG pG.pr) LG').U (jN, jL) :=
    ⟨Set.mem_iInter.2 hN, Set.mem_iInter.1 hy 0⟩
  refine (gs_res _ y (boxSec_le_a pG jN jL) hW _).symm.trans
    (Eq.trans (congrArg _ ?_) (gs_res _ y (boxSec_le_a pG jN jL) hW _))
  refine (Units.mul_right_inj
    ((pullU (Y := pullback G'.hom (jK R)) (pullback.fst G'.hom (jK R)) _ (w.s (jN, jL))) ^ k)).1 ?_
  refine (hs jN jL).trans ?_
  erw [map_sum, Finset.mul_sum]
  have e : ∀ i, ((pullback G'.hom (jK R)).presheaf.map (homOfLE (boxSec_le_b pG jN jL i)).op).hom
      (((prK pG i).app _).hom ((s i).f (fun _ => jN i))) =
      ∑ l, cstHom (pullback.snd G'.hom (jK R)) _ (c i l) *
        ((pullback G'.hom (jK R)).presheaf.map (homOfLE (boxSec_le_b pG jN jL i)).op).hom
          (((prK pG i).app _).hom ((σ l).f (fun _ => jN i))) := fun i => by
    erw [hc i (fun _ => jN i), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    erw [map_mul, map_mul, app_cstHom, res_cstHom, prK_snd]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  erw [map_mul, mul_left_comm]
  exact congrArg₂ (· * ·) (res_cstHom _ _ _).symm (hσ a jN jL).symm
end GlobalTheory.UnifPowAdm
