-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.cor_smul_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:00.083431+00:00
-- url     : https://prove2.me/submissions/0786bb83-ffa7-4aee-b38d-b9023d07ea99

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_90.hex_d7.Def_ReciprocityTheory_GroupCohomology_CupCor
import Definitions.hex_2d.hex_30.Def_ReciprocityTheory_GroupCohomology_ContractNthCastAddCastSucc
import Definitions.hex_c8.hex_76.Def_ReciprocityTheory_GroupCohomology_ResNormalHolds
import Definitions.hex_c7.hex_f8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunctA
import Theorems.hex_d3.hex_f3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_smulPairing_apply
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cupFun_zero_two
import Theorems.hex_84.hex_03.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_trep_dn_zero
import Theorems.hex_40.hex_e4.Thm_ReciprocityTheory_Coh_cupCoh_isCup
import Theorems.hex_2c.hex_f6.Thm_ReciprocityTheory_Coh_cupCor_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (M : TRep ℤ G) [DiscreteTopology M.V] (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (cor : Cx.Hom (M.resSub U).coch M.coch) (hcor : IsCor M U cor)
    (x : M.V) (hx : ∀ g ∈ U, M.rho g x = x) (x' : M.V) (hx' : corFun M U 0 (fun _ => x) ![] = x')
    (y : (trivRep G ℤ).coch.X 2) (hy : (trivRep G ℤ).coch.d 2 y = 0)
    (zU : (M.resSub U).coch.X 2) (hzU : (M.resSub U).coch.d 2 zU = 0)
    (hzU1 : ∀ g, zU.1 g = (show ℤ from y.1 fun i => (g i : G)) • x)
    (z : M.coch.X 2) (hz : M.coch.d 2 z = 0) (hz1 : ∀ g, z.1 g = (show ℤ from y.1 g) • x') :
    cor.H 2 ((M.resSub U).coch.cls 2 zU hzU) = M.coch.cls 2 z hz := by
  let bP := smulPairing M
  let bU : Pairing (M.resSub U) ((trivRep G ℤ).resSub U) (M.resSub U) :=
    ⟨bP.β, bP.cont, fun g m n => bP.equiv g.1 m n⟩
  let x0 : (M.resSub U).coch.X 0 := ⟨fun _ => x, continuous_const⟩
  have hx0 : (M.resSub U).coch.d 0 x0 = 0 := by
    refine Subtype.ext (funext fun g => ?_)
    refine (trep_dn_zero (M.resSub U) x0.1 g).trans ?_
    show M.rho (g 0).1 x - x = 0
    rw [hx _ (g 0).2, sub_self]
  have hry : ((trivRep G ℤ).resSub U).coch.d 2
      ((Pair.res (trivRep G ℤ) U.subtype continuous_subtype_val).hom.f 2 y) = 0 := Cx.Hom.d_f_eq_zero _ hy
  have hcx : M.coch.d 0 (cor.f 0 x0) = 0 := Cx.Hom.d_f_eq_zero _ hx0
  have key : cor.H (0 + 2) (cupCoh bU 0 2 ((M.resSub U).coch.cls 0 x0 hx0)
      (((trivRep G ℤ).resSub U).coch.cls 2 _ hry)) =
      cupCoh bP 0 2 (M.coch.cls 0 (cor.f 0 x0) hcx) ((trivRep G ℤ).coch.cls 2 y hy) :=
    cupCor_holds ℤ G M (trivRep G ℤ) M U bP bU (cupCoh bP) (cupCoh bU) cor cor hU rfl (cupCoh_isCup bP)
      (cupCoh_isCup bU) hcor hcor 0 2 ((M.resSub U).coch.cls 0 x0 hx0) ((trivRep G ℤ).coch.cls 2 y hy)
  obtain ⟨zU', hzU', hzU1', hzU2'⟩ := cupCoh_isCup bU 0 2 x0 _ hx0 hry
  obtain ⟨w, hw, hw1, hw2⟩ := cupCoh_isCup bP 0 2 (cor.f 0 x0) y hcx hy
  rw [hzU2', hw2] at key
  have e1 : zU' = zU := by
    refine Subtype.ext (funext fun g => ?_)
    rw [hzU1', cupFun_zero_two]
    exact (smulPairing_apply M x _).trans (hzU1 g).symm
  have e2 : w = z := by
    refine Subtype.ext (funext fun g => ?_)
    rw [hw1, cupFun_zero_two, hcor, hx']
    exact (smulPairing_apply M x' _).trans (hz1 g).symm
  subst e1 e2
  exact key
end ReciprocityTheory.DiscreteGroups.LocalClassField
