-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.valFam_eigFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:16:02.021073+00:00
-- url     : https://prove2.me/submissions/fd688dbf-b778-430e-86ee-53f221fcaa07

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
import Theorems.hex_34.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_mem_span_of_val
import Theorems.hex_f5.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_frame_values
import Theorems.hex_9e.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_finrank_lie_eq
import Theorems.hex_1f.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_valAt_act
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_mem_genFib
import Theorems.hex_a9.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_val_inc
import Theorems.hex_00.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_lat_eq_iSup
import Theorems.hex_50.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_exists_ne_tauIn
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_06.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_inc_mem_regAt
import Theorems.hex_50.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_lat_isVB_of_smooth
import Theorems.hex_da.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_sameVec_left
import Theorems.hex_09.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isEigFrame_of_sameVec
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_T_eigen_lattice_vector_bundle
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_94.hex_5a.Thm_GlobalTheory_T_lie_model_eigenvectors_action
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_71.hex_30.Thm_PositivityTheory_Xgf_lie_model_eigenvectors_action
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep
open GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists GlobalTheory.CompanionTheory.Ar.Flat.EigVb
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ), (Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) → τ (H.rt : E) = H.rt0 → ∀ (F : Type) [Field F] (βF : c.F →+* F) (y : Sp F ⟶ Xo.XF c), y ≫ pullback.snd _ _ = spMap βF → Set.range y ⊆ U → ∀ (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)) (σ : E →+* ℂ) (n : ℕ) (b : Fin n → Z.V), (Z.eig σ).IsFrameAt b ⟨_, h⟩ → ∃ v : Vecs y n, IsValFam Z y b v ∧ IsEigFrame Xo.univ.t.act (under y) (βF.comp (tauIn c σ)) v := by
  intro E _ _ _ H D l Xo c O _ β Y U Z τ hβ hτ F _ βF y hy _ h σ n b hb
  classical
  obtain ⟨hinj, -, hfr⟩ := id hβ
  haveI : Smooth Y.t.G.hom := Y.t.semi.smooth
  let ξ := Z.ξ₀ ≫ Y.j
  let z := y ≫ Y.j
  let x : Cpt ξ := ⟨_, h⟩
  have hx : x ∈ Z.genFib := mem_genFib Z y h
  obtain ⟨-, -, h3, -⟩ := GlobalTheory.T.eigen_lattice_vector_bundle E H D l Xo c O β Y U Z τ hβ hτ
  obtain ⟨g, cc, ⟨hcli, hcL⟩, hS⟩ := h3 x hx
  choose S hS using hS
  obtain ⟨ER, _, _, ⟨MR⟩⟩ := lieModel_exists Y.X Y.t.G F z
  obtain ⟨ρF, hρF, -⟩ := lieModel_exists_unique_act _ Y.t.G F z ER MR (𝓞 E) Y.t.act.act Y.t.act.hom Y.t.act.one
    Y.t.act.mul Y.t.act.add
  obtain ⟨ev, hev1, hev2, hev3⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring Y.X Y.t.G Z.Ω ξ Z.V Z.M F z h ER MR Z.gen inferInstance
  have hval : ∀ e : Z.M.lat x, Z.M.ValAt z e (MR.pt (ev e)) := fun e => (hev1 e _).2 ⟨e.2, rfl⟩
  have hEig : ∀ (s : E →+* ℂ) (e : Z.M.lat x), (e : Z.V) ∈ Z.eig s x → ∀ a : 𝓞 E,
      ρF a (ev e) = βF (tauIn c s a) • ev e := by
    intro s e he a
    haveI := Y.t.act.hom a
    have hmem : (e : Z.V) ∈ eigSp Z.ρ (Z.inc.comp (tauIn c s)) := he.2
    have hρ : Z.ρ a e = Z.inc (tauIn c s a) • (e : Z.V) := by
      simpa [eigSp, Submodule.mem_iInf, sub_eq_zero] using (Submodule.mem_iInf _).1 hmem a
    have v2 := valAt_act Z.M (Y.t.act.act a) (Z.ρ a) (Z.act a) (hval e)
    rw [← hρF a (ev e)] at v2
    obtain ⟨he', h2⟩ := (hev1 _ _).1 v2
    have hreg : Z.inc (tauIn c s a) ∈ regAt ξ x := inc_mem_regAt Z hinj hfr x hx _
    have h4 : (⟨Z.ρ a e, he'⟩ : Z.M.lat x) = (⟨_, hreg⟩ : regAt ξ x) • e := Subtype.ext hρ
    rw [← h2, h4]
    exact hev2 ⟨_, hreg⟩ _ e (val_inc Z hinj hfr βF y hy h _)
  have hmemL : ∀ i, cc i ∈ Z.M.lat x := fun i => by
    rw [hcL]; exact Submodule.subset_span ⟨i, rfl⟩
  let cL : Fin g → Z.M.lat x := fun i => ⟨cc i, hmemL i⟩
  have hcov : ∀ i, ∃ s, i ∈ S s := by
    intro i
    have h1 : cc i ∈ ⨆ s : E →+* ℂ, Z.eig s x := by
      rw [← lat_eq_iSup Z hinj hfr x hx]; exact hmemL i
    simp_rw [hS] at h1
    rw [Submodule.iSup_span, ← Set.image_iUnion] at h1
    have h2 := Submodule.span_le_restrictScalars (regAt ξ x) Z.Ω _ h1
    by_contra hn
    push_neg at hn
    refine hcli.notMem_span_image (s := ⋃ s, (S s : Set (Fin g))) (x := i) ?_ h2
    simpa using hn
  have hfin : Module.finrank F ER = g := by
    rw [finrank_lie_eq Y.t.G ξ z h Z.M MR]
    obtain ⟨W, hW, b₀, hb₀, hf⟩ := lat_isVB_of_smooth Y.t.semi.smooth Z.M x (Set.mem_univ _)
    have hL := (hf x (Set.mem_univ _) hW).2
    have htop : Submodule.span Z.Ω (Set.range cc) = ⊤ := by
      rw [eq_top_iff, ← hb₀, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h1 : b₀ j ∈ Z.M.lat x := by
        rw [hL]; exact Submodule.subset_span ⟨j, rfl⟩
      rw [hcL] at h1
      exact Submodule.span_le_restrictScalars (regAt ξ x) Z.Ω _ h1
    have h2 := finrank_span_eq_card hcli
    rw [htop, finrank_top] at h2
    simpa using h2
  have hbmem : ∀ i, b i ∈ Z.eig σ x := fun i => by
    rw [hb.2]; exact Submodule.subset_span ⟨i, rfl⟩
  let bL : Fin n → Z.M.lat x := fun i => ⟨b i, (hbmem i).1⟩
  have hcE : ∀ s, ∀ i ∈ S s, cc i ∈ Z.eig s x := fun s i hi => by
    rw [hS s]; exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hcLs : ∀ e : Z.M.lat x, e ∈ Submodule.span (regAt ξ x) (Set.range cL) := by
    intro e
    refine mem_span_of_val _ e ?_
    have h1 : Subtype.val '' Set.range cL = Set.range cc := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← hcL]
    exact e.2
  obtain ⟨li, sp⟩ := frame_values (A := regAt ξ x) (L := Z.M.lat x) ev
    (fun a => by
      obtain ⟨s, hs⟩ := a.2
      exact ⟨_, fun e => hev2 a _ e ⟨h, s, hs, rfl⟩⟩) hev3 hfin cL hcli hcLs S hcov
    (fun a => (ρF a : ER →ₗ[F] ER)) (fun s a => βF (tauIn c s a))
    (fun s i hi a => hEig s (cL i) (hcE s i hi) a)
    (fun s t hst => exists_ne_tauIn βF s t hst) σ bL hb.1 (hb.2.symm.trans (hS σ))
  have hmemE : ∀ u, u ∈ eigSp ρF (βF.comp (tauIn c σ)) ↔ ∀ a, ρF a u = βF (tauIn c σ a) • u := by
    intro u
    simp [eigSp, Submodule.mem_iInf, sub_eq_zero]
  have final : IsEigFrame Y.t.act z (βF.comp (tauIn c σ)) (fun k => MR.pt (ev (bL k))) := by
    refine (((GlobalTheory.T.lie_model_eigenvectors_action Y.X F Y.t.G z ER MR).2 (𝓞 E) Y.t.act ρF _ hρF).2 n _).2 ⟨li, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      exact (hmemE _).2 (hEig σ (bL k) (hbmem k))
    · intro w hw
      exact sp w ((hmemE w).1 hw)
  choose v hv using fun k => exists_sameVec_left Y y (MR.pt (ev (bL k)))
  exact ⟨v, fun k => ⟨_, hval (bL k), hv k⟩, isEigFrame_of_sameVec Y y _ v _ hv final⟩
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
