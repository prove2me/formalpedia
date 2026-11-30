-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.Frame.lev_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:57.560056+00:00
-- url     : https://prove2.me/submissions/8c827153-dc75-4776-9010-95ba909077c1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_HWL_Cmp_Frame_d_transport
import Theorems.hex_4b.hex_2b.Thm_GlobalTheory_HWL_Cmp_Frame_lev_transport
import Theorems.hex_5f.hex_1b.Thm_P2M_GlobalTheory_HWL_Cmp_Frame__D_smulA_4bca280a9f0e
import Theorems.hex_27.hex_d5.Thm_GlobalTheory_HWL_Cmp_Frame_finsum_coeff_one
import Theorems.hex_cf.hex_62.Thm_GlobalTheory_HWL_Cmp_Frame_Dl_transport
import Theorems.hex_22.hex_0c.Thm_GlobalTheory_HWL_Cmp_Frame_bT_sum
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_HWL_Cmp_map_actS
import Theorems.hex_16.hex_cb.Thm_P2M_GlobalTheory_HWL_Cmp_toL___d38b95f1eed7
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
theorem _root_.solution (hinv : ∀ a : LetA LL n, γL R Γ.gam a = a → ∃ c, a = cst c)
    (f : LatHom T.L T'.L) (hT : IsCrys PD T.ρ) (hT' : IsCrys PD T'.ρ) (F : Frame Dc Mo T) (F' : Frame Dc Mo T')
    (i : ZMod n) (ζ : LL) (x : ↥(Mo.N T)) (hx : E.map f (x : E.DD T) ∈ Mo.N T') (k : ℤ) :
    F'.lev bT i ζ ⟨E.map f (x : E.DD T), hx⟩ k =
      AlgebraTensorModule.map f.f (LinearMap.id : B →ₗ[Qp] B) (F.lev bT i ζ x k) := by
  let H : Matrix (Fin F'.r) (Fin F.r) (LetA O n) := fun j p =>
    F'.nb.repr ⟨E.map f (F.nb p : E.DD T), Mo.map_N f hT hT' _ (F.nb p).2⟩ j
  have hH : ∀ p, E.map f (F.nb p : E.DD T) = ∑ j, H j p • (F'.nb j : E.DD T') := by
    intro p
    have := congrArg Subtype.val
      (F'.nb.sum_repr ⟨E.map f (F.nb p : E.DD T), Mo.map_N f hT hT' _ (F.nb p).2⟩)
    simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using this.symm
  have hfA : ∀ (a : LetA O n) (z : E.DD T), E.map f (a • z) = a • E.map f z := by
    intro a z
    rw [← algebraMap_smul R.EE a z, map_smul, algebraMap_smul]
  have hHG : H * F.Gm Γ.gam = F'.Gm Γ.gam * H.map (letγ (R.γ₀ Γ.gam)) := by
    ext1 j p
    have h1 := E.map_γ f Γ.gam (F.nb p : E.DD T)
    rw [F.Gm_def, hH, map_sum, map_sum] at h1
    simp only [hfA, hH, γD_smulA, F'.Gm_def] at h1
    have h2 : ∑ a, F.Gm Γ.gam a p • ∑ b, H b a • F'.nb b =
        ∑ a, letγ (R.γ₀ Γ.gam) (H a p) • ∑ b, F'.Gm Γ.gam b a • F'.nb b := Subtype.ext (by simpa using h1)
    have h3 := congrArg (fun z => F'.nb.repr z j) h2
    simp only [map_smul, map_sum, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.finset_sum_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h3
    simp only [Matrix.mul_apply, Matrix.map_apply]
    simpa only [mul_comm] using h3
  have hVU : F'.V * F'.U = 1 := mul_eq_one_comm.mp F'.UV
  have hγV : F'.V.map (γL R Γ.gam) = F'.V * (F'.Gm Γ.gam).map (toL O LL n) := by
    have h2 : F'.U.map (γL R Γ.gam) * F'.V.map (γL R Γ.gam) = 1 := by
      rw [← Matrix.map_mul, F'.UV, Matrix.map_one _ (map_zero _) (map_one _)]
    calc F'.V.map (γL R Γ.gam) = F'.V * ((F'.Gm Γ.gam).map (toL O LL n) * F'.U.map (γL R Γ.gam)) *
          F'.V.map (γL R Γ.gam) := by rw [F'.GU, hVU, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hfix : (F'.V * H.map (toL O LL n) * F.U).map (γL R Γ.gam) = F'.V * H.map (toL O LL n) * F.U := by
    have h4 : (H.map (toL O LL n)).map (γL R Γ.gam) = (H.map (letγ (R.γ₀ Γ.gam))).map (toL O LL n) := by
      ext1 j p
      exact (toL_γ R _ _).symm
    rw [Matrix.map_mul, Matrix.map_mul, hγV, h4, Matrix.mul_assoc F'.V, ← Matrix.map_mul, ← hHG, Matrix.map_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, F.GU, Matrix.mul_assoc]
  choose Cm hCm using fun j p => hinv _ (congrFun (congrFun hfix j) p)
  have hU : H.map (toL O LL n) * F.U.map (RingHom.id _) =
      toL O LL n 1 • (F'.U * (Matrix.of Cm).map cst) := by
    have : (Matrix.of Cm).map cst = F'.V * H.map (toL O LL n) * F.U := by
      ext1 j p
      exact (hCm j p).symm
    rw [this, map_one, one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F'.UV, Matrix.one_mul]
    rfl
  have hh : ∀ (a : LL ⊗[Qp] B) (z : T.V ⊗[Qp] B),
      AlgebraTensorModule.map f.f (LinearMap.id : B →ₗ[Qp] B) (a • z) =
        a • AlgebraTensorModule.map f.f (LinearMap.id : B →ₗ[Qp] B) z := by
    intro a z
    have := map_actS f.f (AlgHom.id Qp B) a z
    rwa [Algebra.TensorProduct.map_id] at this
  have hd := d_transport bT F F' (RingHom.id _) (fun _ h => h) (RingHom.id _) (fun _ => rfl)
    (AlgebraTensorModule.map f.f (LinearMap.id : B →ₗ[Qp] B)).toAddMonoidHom hh 1 (by simp) H
    (fun j => by
      rw [map_one, one_smul, LinearMap.toAddMonoidHom_coe, ← hP.nat f hT hT' _ (Mo.map_N f hT hT' _ (F.nb j).2)]
      exact bT_sum hP hT' _ _ _ (hH j)) _ hU
  have := lev_transport bT F F' (RingHom.id _) (fun _ h => h) i i ζ ζ 1 one_ne_zero
    (fun f => by rw [PowerSeries.rescale_one]; rfl) 1 1 (by simp) H _ hU (RingHom.id _) (fun _ => rfl)
    x ⟨E.map f (x : E.DD T), hx⟩ (by
      rw [one_smul, one_smul]
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ← hH, ← hfA, ← map_sum, RingHom.id_apply]
      congr 1
      simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using
        (congrArg Subtype.val (F.nb.sum_repr x)).symm) _
    (Dl_transport bT F F' _ i i (fun z => hh _ z) _ hd) k
  rw [this, map_one, finsum_coeff_one]
  simp
end GlobalTheory.HWL.Cmp.Frame
