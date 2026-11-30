-- Prove2me | solution 1 for P2M_GlobalTheory_HWL_Cmp_Frame_lev___3e5cdbfc32e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:47:15.926006+00:00
-- url     : https://prove2.me/submissions/635ccb7c-f710-44f4-a4e3-ccf0927a4e0e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
import Theorems.hex_be.hex_09.Thm_P2M_GlobalTheory_HWL_Cmp_Disc_b____350e03b3f948
import Theorems.hex_ba.hex_c1.Thm_GlobalTheory_HWL_Cmp_Disc_Q_unit
import Theorems.hex_5c.hex_7a.Thm_GlobalTheory_HWL_Cmp_Q_pow_cancel
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_HWL_Cmp_Frame_d_transport
import Theorems.hex_4b.hex_2b.Thm_GlobalTheory_HWL_Cmp_Frame_lev_transport
import Theorems.hex_78.hex_35.Thm_GlobalTheory_HWL_Cmp_Frame_expand
import Theorems.hex_9e.hex_9c.Thm_P2M_GlobalTheory_HWL_Cmp_Frame__D_smulA_a97517becac9
import Theorems.hex_cf.hex_62.Thm_GlobalTheory_HWL_Cmp_Frame_Dl_transport
import Theorems.hex_22.hex_0c.Thm_GlobalTheory_HWL_Cmp_Frame_bT_sum
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_HWL_Cmp_map_actS
import Theorems.hex_ea.hex_5a.Thm_P2M_GlobalTheory_HWL_Cmp_toL___0e48fcdf6391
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
variable {R : WSer Γ} {b₀ : LetA O n →+* LL ⊗[Qp] B} {tS zS : BdR}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
open GlobalTheory.HWL.Cmp.Frame
variable {Dc : Disc R b₀ tS zS} {Mo : WN E zl} {T T' : LocLat G Qp LL O}
variable (bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B)
variable {bT} {ιdR : Ai →+* BdR} {p1 : Ai}
  {βdR : ∀ T : LocLat G Qp LL O, TW (O ⊗[Zl] Ai) T →+ T.V ⊗[Qp] BdR} (hP : IsPer Mo b₀ ιdR p1 βdR bT)
include hP
namespace GlobalTheory.HWL.Cmp.Frame
theorem _root_.solution (hT : IsCrys PD T.ρ) (F : Frame Dc Mo T) (i : ZMod n) (ζ : LL)
    (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) (x : ↥(Mo.N T)) (m : ℕ)
    (hx : R.Q ^ m • E.φD T (x : E.DD T) ∈ Mo.N T) (k : ℤ) :
    F.lev bT i ζ ⟨R.Q ^ m • E.φD T (x : E.DD T), hx⟩ k =
      ∑ᶠ j : ℕ, PowerSeries.coeff j (R.lev i ζ (R.Q ^ m)) •
        (((PD.p : LL) ^ (k - (j : ℤ))) •
          φVB PD (LL := LL) (V := T.V) (F.lev bT (i - 1) (ζ ^ PD.p) x (k - (j : ℤ)))) := by
  have hp : (PD.p : LL) ≠ 0 := by
    intro h0
    have := Γ.v_l
    rw [h0, AddValuation.map_zero] at this
    exact WithTop.top_ne_coe (this.trans WithTop.coe_one.symm)
  have hd := d_transport bT F F (φL LL n PD.p).toRingHom Dc.φ_mem
    (Algebra.TensorProduct.map (AlgHom.id Qp LL) PD.φ).toRingHom
    Dc.J_φ (φVB PD (LL := LL) (V := T.V)).toAddMonoidHom
    (fun a m => map_actS LinearMap.id PD.φ a m) (R.Q ^ F.m) (by rw [map_pow]; exact Dc.Q_unit.pow _) F.Pm
    (fun j => by
      have hj : R.Q ^ F.m • E.φD T (F.nb j : E.DD T) ∈ Mo.N T := by
        rw [F.Pm_def]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (F.nb i).2
      rw [LinearMap.toAddMonoidHom_coe, smulS_def, ← hP.frob T hT _ _ hj]
      exact bT_sum hP hT _ _ _ (F.Pm_def j)) F.Cm F.PU
  refine lev_transport bT F F (φL LL n PD.p).toRingHom Dc.φ_mem i (i - 1) ζ (ζ ^ PD.p) _ hp
    (Dc.ex_φ i ζ hζ) (R.Q ^ F.m) _ (Q_pow_cancel R _) F.Pm F.Cm F.PU (letφ R.φ₀).toRingHom (toL_φ R) x _ ?_ _
    (Dl_transport bT F F _ i (i - 1) (fun z => ?_) _ hd) k
  · apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ← F.Pm_def]
    rw [F.expand _ (letφ R.φ₀).toRingHom (φD_smulA T) x]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ring
  · have h1 : letφ R.φ₀ (letE (i - 1) : LetA O n) = letE i := by
      funext k
      by_cases h : k = i
      · subst h; simp [letφ, letE]
      · have h' : k - 1 ≠ i - 1 := fun e => h (sub_left_injective e)
        simp [letφ, letE, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    have h2 := map_actS (LinearMap.id : T.V →ₗ[LL] T.V) PD.φ (b₀ (letE (i - 1))) z
    rw [← Dc.b₀_φ, h1] at h2
    exact h2
end GlobalTheory.HWL.Cmp.Frame
