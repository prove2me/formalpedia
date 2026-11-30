-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.Frame.dR_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:33:14.188074+00:00
-- url     : https://prove2.me/submissions/6a2841fd-7075-427f-ab8f-4f68c6518b9c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
import Theorems.hex_ac.hex_5a.Thm_GlobalTheory_HWL_Cmp_Disc_J_jA
import Theorems.hex_ec.hex_9d.Thm_GlobalTheory_HWL_Cmp_Disc_ex_jA
import Theorems.hex_89.hex_b5.Thm_GlobalTheory_HWL_Cmp_Disc_lev_letE
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_HWL_Cmp_Frame_lev_apply
import Theorems.hex_fd.hex_0e.Thm_P2M_GlobalTheory_HWL_Cmp_Frame__V_smul_sub_1723f3d10455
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
omit hP
namespace GlobalTheory.HWL.Cmp.Frame
theorem _root_.solution (F : Frame Dc Mo T) (i : ZMod n) (ζ : LL) (ι : LL →ₐ[Qp] BdR)
    (h1 : ∀ c : K₀, ι (Γ.emb i c) = algebraMap K₀ BdR c) (h2 : ι ζ = zS) (x : ↥(Mo.N T)) (k : ℤ) :
    ιV PD (LL := LL) (V := T.V) (F.lev bT i ζ x k) -
      ∑ j, cz (Dc.ex i ζ (F.a x j)) (k + (F.w : ℤ)) • ιV PD (LL := LL) (V := T.V) (F.d bT j) ∈ compKer T ι := by
  have hψ : Algebra.TensorProduct.productMap ι (PD.ι.restrictScalars Qp) (b₀ (letE i)) = 1 := by
    have h3 : ∀ m : ℕ, Algebra.TensorProduct.productMap ι (PD.ι.restrictScalars Qp) (b₀ (letE i)) - 1 ∈
        PD.Fil ((m + 1 : ℕ) : ℤ) := by
      intro m
      have := Dc.taylor i ζ ι h1 h2 (Dc.jA (letE i)) (m + 1)
      rw [Dc.J_jA, Dc.ex_jA, Dc.lev_letE, if_pos rfl, Finset.sum_eq_single 0] at this
      · simpa using this
      · intro j _ hj
        simp [PowerSeries.coeff_one, hj]
      · simp
    refine sub_eq_zero.mp (PD.Fil_sep _ fun a => ?_)
    exact antitone_int_of_succ_le PD.Fil_anti (show a ≤ ((a.toNat + 1 : ℕ) : ℤ) by omega) (h3 a.toNat)
  rw [lev_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have h4 := ιV_smul_sub (PD := PD) ι (b₀ (letE i)) (F.d bT j)
  rw [hψ] at h4
  have h5 : ∀ z : T.V ⊗[Qp] BdR, mulVR T (1 : BdR) z = z := by
    intro z
    change mulR (LL := LL) T.V BdR 1 z = z
    simp
  rwa [h5] at h4
end GlobalTheory.HWL.Cmp.Frame
