-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lambda_of_matrixCongruences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:20.18599+00:00
-- url     : https://prove2.me/submissions/04a8efec-d0de-4e94-b3ad-59a9006403ab

import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Definitions.hex_f1.hex_45.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GaloisActionFrobeniusComm
import Theorems.hex_ce.hex_96.Thm_Formalism_MainNotions_N_Ln03_Pf_lambda_coe_eq_frobenius_pow
import Theorems.hex_2d.hex_5c.Thm_Formalism_MainNotions_N_Ln03_Pf_coord_t_sum
import Theorems.hex_e9.hex_4c.Thm_Formalism_MainNotions_N_Ln03_Pf_coord_t_const_smul
import Theorems.hex_0c.hex_c1.Thm_Formalism_MainNotions_N_Ln03_Pf_comparison_pi0_smul_eq_zero
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f5.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_X
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_1f.hex_0d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T₁ T₂ : LocLat G Qp LL O} {C₁ : Coord W (baseIdOf hR) T₁} {C₂ : Coord W (baseIdOf hR) T₂}
  {F : LatHom T₁.L T₂.L} {c : ZMod n} {ell : ℕ} {r₁ r₂ : ℕ}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hC : CoordHom C₁ C₂ F) (hD : MemD W F c) (e₁ : Fin r₁ → C₁.V)
    (e₂ : Fin r₂ → C₂.V) (P : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O))
    (he₁ : ∀ k, e₁ k ∈ (latOf C₁).N (c - (ell : ZMod n)))
    (he₂ : ∀ l, e₂ l ∈ (latOf C₂).N (c - (ell : ZMod n)))
    (prLIs : ∀ k, (latHomOf hC).f (e₁ k) -
        ∑ l, PowerSeries.C (LinearMap.toMatrix' P l k) • e₂ l ∈
      E.sm (PowerSeries.X : PowerSeries O) ((latOf C₂).N (c - (ell : ZMod n)))) :
    ∀ k, dmapOf hD (lamOf C₁ c ell e₁ k) =
      ∑ l, algebraMap O LL (LinearMap.toMatrix' P l k) • lamOf C₂ c ell e₂ l := by
  intro k
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (prLIs k)
  have hX := hyx
  rw [LinearMap.lsmul_apply] at hX
  change (PowerSeries.X : PowerSeries O) • y = hC.f (e₁ k) - ∑ l, PowerSeries.C (LinearMap.toMatrix' P l k) • e₂ l at hX
  have hfe : hC.f (e₁ k) =
      ∑ l, PowerSeries.C (LinearMap.toMatrix' P l k) • e₂ l + (PowerSeries.X : PowerSeries O) • y := by
    rw [hX]
    abel
  have ht : C₂.t (c - (ell : ZMod n)) (hC.f (e₁ k)) =
      ∑ l, (LinearMap.toMatrix' P l k) • C₂.t (c - (ell : ZMod n)) (e₂ l) +
        W.π₀ • C₂.t (c - (ell : ZMod n)) y := by
    rw [hfe, Coord.t_add, coord_t_sum, C₂.t_smul, BaseId.d_X]
    simp only [coord_t_const_smul]
  have hy' : C₂.t (c - (ell : ZMod n)) y ∈ W.N T₂ := hy
  have hx : W.map F (C₁.t (c - (ell : ZMod n)) (e₁ k)) ∈ W.N T₂ :=
    W.map_N F hC.crys hC.crys' _ (he₁ k)
  have hsplit : (⟨W.map F (C₁.t (c - (ell : ZMod n)) (e₁ k)), hx⟩ : ↥(W.N T₂)) =
      ∑ l, (LinearMap.toMatrix' P l k) •
          (⟨C₂.t (c - (ell : ZMod n)) (e₂ l), he₂ l⟩ : ↥(W.N T₂)) +
        W.π₀ • (⟨C₂.t (c - (ell : ZMod n)) y, hy'⟩ : ↥(W.N T₂)) := by
    apply Subtype.ext
    show W.map F (C₁.t (c - (ell : ZMod n)) (e₁ k)) = _
    rw [← hC.coord_hom_map_trace, ht]
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  have hcmp : W.cmp T₂ ⟨W.map F (C₁.t (c - (ell : ZMod n)) (e₁ k)), hx⟩ =
      ∑ l, algebraMap O LL (LinearMap.toMatrix' P l k) •
        W.cmp T₂ ⟨C₂.t (c - (ell : ZMod n)) (e₂ l), he₂ l⟩ := by
    rw [hsplit, map_add, map_sum, comparison_pi0_smul_eq_zero hR, add_zero]
    simp only [W.cmp_smul]
  have hL : ∀ l, ((lamOf C₂ c ell e₂ l : Dc W T₂ c) : T₂.V ⊗[Qp] B) =
      ((φVB PD (LL := LL) (V := T₂.V) : Module.End LL (T₂.V ⊗[Qp] B)) ^ ell)
        (W.cmp T₂ ⟨_, he₂ l⟩) := fun l => lambda_coe_eq_frobenius_pow C₂ c ell e₂ l (he₂ l)
  apply Subtype.ext
  calc ((dmapOf hD (lamOf C₁ c ell e₁ k) : Dc W T₂ c) : T₂.V ⊗[Qp] B)
      = pfMapFl_Fb F (((φVB PD (LL := LL) (V := T₁.V) : Module.End LL (T₁.V ⊗[Qp] B)) ^ ell)
          (W.cmp T₁ ⟨_, he₁ k⟩)) := by
        rw [← lambda_coe_eq_frobenius_pow C₁ c ell e₁ k (he₁ k)]
        rfl
    _ = ((φVB PD (LL := LL) (V := T₂.V) : Module.End LL (T₂.V ⊗[Qp] B)) ^ ell)
          (W.cmp T₂ ⟨W.map F (C₁.t (c - (ell : ZMod n)) (e₁ k)), hx⟩) := by
        rw [← pfMapFl_φpow F ell, ← W.cmp_map F hC.crys hC.crys' ⟨_, he₁ k⟩ hx]
    _ = ∑ l, algebraMap O LL (LinearMap.toMatrix' P l k) •
          ((φVB PD (LL := LL) (V := T₂.V) : Module.End LL (T₂.V ⊗[Qp] B)) ^ ell)
            (W.cmp T₂ ⟨_, he₂ l⟩) := by
        rw [hcmp, map_sum]
        simp only [map_smul]
    _ = _ := by
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, hL]
end Formalism.MainNotions.N.Ln03.Pf
