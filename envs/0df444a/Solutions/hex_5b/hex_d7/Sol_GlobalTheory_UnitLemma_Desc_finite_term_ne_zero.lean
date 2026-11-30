-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Desc.finite_term_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:39.0334+00:00
-- url     : https://prove2.me/submissions/5e313f4c-145f-4fc7-b318-1402a49a08cc

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero
import Theorems.hex_97.hex_b9.Thm_GlobalTheory_UnitLemma_Desc_exists_ub
import Theorems.hex_c0.hex_04.Thm_P2M_GlobalTheory_UnitLemma_Desc_exists_lb__210129ebe7e8
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_UnitLemma_Desc_small_card
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cb.hex_fb.Thm_GlobalTheory_T_card_lattices_idempotent_position_bounded
import Theorems.hex_04.hex_26.Thm_GlobalTheory_T_exists_lattice_idempotent_position_involution_stable
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.Desc
theorem _root_.solution : ∀ (K : UQ) (B : InvAlg K) (ι : Type) [Fintype ι] (e π : ι → B.A) (S : Finset ι),
    B.P.Separable → IsFrame B e π S → ∀ (I I' : Finset ι), I ⊆ S → I' ⊆ S → ∀ u s : B.A, IsUnit u → IsUnit s →
    {M ∈ B.Lin | term B π I I' u s M ≠ 0}.Finite := by
  intro K B ι _ e π S hsep hF I I' hI hI' u s hu hs
  set a : K.O := (Nat.card (IsLocalRing.ResidueField K.O) : K.O)
  have ha : K.Small a := small_card K
  obtain ⟨N, hN⟩ := GlobalTheory.T.exists_lattice_idempotent_position_involution_stable K B ι e π S a hsep ha hF
  obtain ⟨C, hC⟩ := GlobalTheory.T.card_lattices_idempotent_position_bounded K B ι e π S a hsep ha hF N
  have he : ∀ i, IsIdempotentElem (e i) := fun i => hF.1.1.idem i
  have he0 : ∀ i, e i ≠ 0 := by
    intro i
    obtain ⟨f, hf, hf0, -, hS, hnS⟩ := hF.1.2 i
    by_cases hi : i ∈ S
    · rw [(hS hi).1]; exact hf0
    · obtain ⟨h1, h2⟩ := hnS hi
      intro h
      apply hf0
      have : f * e i = f := by rw [h2, mul_add, hf.eq, h1, add_zero]
      rw [h, mul_zero] at this
      exact this.symm
  have hπ : ∀ J ⊆ S, IsUnit (∏ j ∈ J, π j) := fun J hJ =>
    Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun j hj => (hF.2 j (hJ hj)).1.1)
  choose H hH using fun i y => exists_ub B a ha (e i) (he i) (he0 i) y
  choose Lo hLo using fun i t => exists_lb' B a ha (e i) (he i) (he0 i) N t
  let Ys := I.powerset.image (fun J => (∏ j ∈ J, π j) * u)
  let Ss := I'.powerset.image (fun J => (∏ j ∈ J, π j) * s)
  let P : Set (ι → ℤ) := ⋃ y ∈ (Ys : Set B.A), ⋃ t ∈ (Ss : Set B.A),
    Set.pi Set.univ (fun i => Set.Icc (Lo i t) (H i y))
  have hP : P.Finite := Set.Finite.biUnion Ys.finite_toSet fun y _ =>
    Set.Finite.biUnion Ss.finite_toSet fun t _ => Set.Finite.pi (fun i => Set.finite_Icc _ _)
  refine (hP.biUnion fun p _ => (hC p).1).subset ?_
  rintro M ⟨hML, hMt⟩
  obtain ⟨p, hp⟩ := hN M hML
  have h1 : dlt π I (indM B M) u ≠ 0 := left_ne_zero_of_mul hMt
  have h2 : dlt π I' (indD B M) s ≠ 0 := right_ne_zero_of_mul hMt
  obtain ⟨J, hJ, hJ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨J', hJ', hJ0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have hyM : (∏ j ∈ J, π j) * u ∈ M := by
    by_contra h; apply hJ0; simp [indM, h]
  have htD : InDual B ((∏ j ∈ J', π j) * s) M := by
    by_contra h; apply hJ0'; simp [indD, h]
  have hyU : IsUnit ((∏ j ∈ J, π j) * u) :=
    (hπ J ((Finset.mem_powerset.1 hJ).trans hI)).mul hu
  have htU : IsUnit ((∏ j ∈ J', π j) * s) :=
    (hπ J' ((Finset.mem_powerset.1 hJ').trans hI')).mul hs
  refine Set.mem_biUnion (x := p) ?_ hp
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hJ))
    (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hJ')) ?_)
  intro i _
  exact ⟨hLo i _ htU M (p i) (hp i).1 htD, hH i _ hyU (p i) ((hp i).2 _ hyM)⟩
end GlobalTheory.UnitLemma.Desc
