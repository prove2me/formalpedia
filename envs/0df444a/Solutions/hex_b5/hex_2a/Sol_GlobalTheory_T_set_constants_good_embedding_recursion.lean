-- Prove2me | solution 1 for GlobalTheory.T.set_constants_good_embedding_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:51.435095+00:00
-- url     : https://prove2.me/submissions/e3247907-ccec-432f-82b8-080e5587f5ec

import Mathlib
import Definitions.hex_36.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SetConstantsGoodEmbeddingRecursion
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_fc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SetConstantsGoodEmbeddingRecursionStatement
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_22.hex_06.Thm_GlobalTheory_BigTrdeg_evC_ne_zero_of_nonZeroComp
import Theorems.hex_b9.hex_fd.Thm_GlobalTheory_BigTrdeg_exists_mem_dom
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_BigTrdeg_exists_rdU_ne_zero
import Theorems.hex_bb.hex_12.Thm_GlobalTheory_BigTrdeg_isSec_rd
import Theorems.hex_b0.hex_ed.Thm_GlobalTheory_BigTrdeg_ratiosFree_of_definite
import Theorems.hex_cc.hex_d7.Thm_GlobalTheory_BigTrdeg_ratiosFree_of_proper
import Theorems.hex_c7.hex_e2.Thm_GlobalTheory_BigTrdeg_trdeg_of_ratiosFree
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_CompModel_exists_frame_iff
import Theorems.hex_17.hex_91.Thm_GlobalTheory_CompModel_exists_model
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_CompModel_exists_open_same_model
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_05.hex_85.Thm_GlobalTheory_ProperFromMinimum_exists_compact
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_68.hex_47.Thm_GlobalTheory_Reg_IdemCusp_isIdemFn_of_isSec
import Theorems.hex_ed.hex_4a.Thm_GlobalTheory_Reg_IdemCusp_laU_zero
import Theorems.hex_a3.hex_1f.Thm_GlobalTheory_Reg_IdemCusp_rdU_mul
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Reg_exists_idem_section
import Theorems.hex_3c.hex_45.Thm_GlobalTheory_Reg_sec_eq_zero_of_generic_values
import Theorems.hex_4e.hex_b5.Thm_GlobalTheory_RunWts_weights_of_run
import Theorems.hex_73.hex_46.Thm_GlobalTheory_SmoothPointFamily_exists_holomorphic_family
import Theorems.hex_26.hex_8f.Thm_GlobalTheory_SupGeneric_frBor_of_frMap
import Theorems.hex_a2.hex_67.Thm_GlobalTheory_SupGeneric_isFractionRing_chart
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_exists_algIndep_tuple_near
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_51.hex_9f.Thm_GlobalTheory_generic_points_dense
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_9b.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_trans
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
noncomputable section
namespace GlobalTheory.CompModel
section Free
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem evC_eq_zero_iff {U : Formalism.L2.PjFree.Unf Xo c σ r} (hU : Formalism.L2.PjFree.IsUnf U) {h : GenFrEx Xo c}
    {k : U.Comp} {Z : Comp Xo c} (hk : CarriesGeneric U h k Z) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c}
    (hf : f ∈ sec Xo c a n) : evC h Z f = 0 ↔ ∀ x ∈ (U.X k).dom, Formalism.L2.PjFree.rdU U f k x = 0 := by
  obtain ⟨x₀, hx₀, hiff⟩ := exists_frame_iff hk
  refine ⟨fun h0 x hx => ?_, fun h0 => (hiff a n f hf).2 (h0 x₀ hx₀)⟩
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨χ, hχ, hi, h1, hz⟩ := exists_idem_section E H Dw l Xo c hL h (hA h) Z
  have hmul : ∀ Z' : Comp Xo c, evC h Z' (χ * f) = evC h Z' χ * evC h Z' f := fun Z' => by
    simp only [evC, evR, evalAt_mul]
  have hχf : χ * f = 0 := by
    refine sec_eq_zero_of_generic_values E H Dw l Xo c hL h (hA h) _ _ _ (sec_mul Xo c 0 a 0 n hχ hf) fun Z' => ?_
    rw [hmul]
    by_cases hZ : Z' = Z
    · rw [hZ, h0, mul_zero]
    · rw [hz Z' hZ, zero_mul]
  have hD : Dom (E := E) 0 0 := ⟨fun τ _ _ _ => le_rfl, Even.zero⟩
  have hs := hU.2.2.2.2.1 0 0 hD χ hχ k
  rw [IdemCusp.laU_zero] at hs
  have hid : IdemCusp.IsIdemFn (U.X k) (Formalism.L2.PjFree.rdU U χ k) := by
    refine IdemCusp.isIdemFn_of_isSec _ hs ?_
    have := congrFun (IdemCusp.rdU_mul U χ χ) k
    rw [hi] at this
    exact this.symm
  have hT : Set.MapsTo (Formalism.L2.PjFree.rdU U χ k) (U.X k).dom ({0, 1} : Set ℂ) := by
    intro s hs
    rcases hid.1 _ hs with h | h <;> simp [h]
  have hc := (GlobalTheory.frames_isConnected E r (U.X k)).isPreconnected.constant_of_mapsTo
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete hid.2.1.continuousOn hT hx hx₀
  have hne : Formalism.L2.PjFree.rdU U χ k x ≠ 0 := by
    rw [hc]
    intro h2
    rw [← hiff 0 0 χ hχ, h1] at h2
    exact one_ne_zero h2
  have hp := congrFun (congrFun (IdemCusp.rdU_mul U χ f) k) x
  rw [hχf, map_zero] at hp
  exact (mul_eq_zero.1 hp.symm).resolve_left hne
end Free
end GlobalTheory.CompModel
end
end
section
noncomputable section
namespace GlobalTheory.CompModel
section Free
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem exists_comp (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (h : GenFrEx Xo c) (k : U.Comp) : ∃ Z, CarriesGeneric U h k Z := by
  classical
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨x₁, hx₁⟩ := (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  obtain ⟨C, ψ₀, z₀, t₀, hz₀, hb₀⟩ := hA h (CAt σ) (U.un k ⟨x₁, hx₁⟩)
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  have huniq := fun φ : C.R →ₐ[c.F] CAt σ =>
    (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c C.R (CAt σ) φ C.y).1
  haveI := C.sm
  haveI := GlobalTheory.SupGeneric.isFractionRing_chart C
  let φ₀ : C.R →+* ℂ := ψ₀.toRingHom
  have hφ₀ : φ₀.comp (algebraMap c.F C.R) = σ := RingHom.ext fun a => ψ₀.commutes a
  obtain ⟨m, s, B, ψ, S, ε, hB, hε, hψ, hd, hnear⟩ :=
    GlobalTheory.SmoothPointFamily.exists_holomorphic_family c.F C.R σ φ₀ hφ₀
  let ψ' : (Fin m → ℂ) → (C.R →ₐ[c.F] CAt σ) := fun b =>
    if hb : b ∈ B then
      { (show C.R →+* CAt σ from ψ b) with commutes' := fun a => RingHom.congr_fun (hψ b hb).1 a }
    else ψ₀
  have hψ' : ∀ b ∈ B, ∀ a, Formalism.L2.PjFree.toC (ψ' b a) = ψ b a := by
    intro b hb a
    simp only [ψ', dif_pos hb]
    rfl
  choose z hz using fun b => hL.bc _ _ (ψ' b) C.y
  obtain ⟨h1, h2⟩ := hnear φ₀ hφ₀ (fun a _ => by simpa using hε)
  have e₀ : ψ' (fun i => φ₀ (s i)) = ψ₀ := AlgHom.ext fun a => by
    have := hψ' _ h1 a
    rw [h2] at this
    exact this
  have hz₀' : z₀ = z fun i => φ₀ (s i) := huniq ψ₀ _ _ hz₀ (e₀ ▸ hz _)
  obtain ⟨B₁, hB₁, hb₁, hloc⟩ := exists_open_same_model U hσ hU C.y ψ' z hB
    (fun a => (hd a).congr fun b hb => hψ' b hb a) (fun b _ => hz b) h1 (hz₀' ▸ hinv _ _ _ hb₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hB₁ _ hb₁
  obtain ⟨P, hP, hPε⟩ := GlobalTheory.generic_points_dense GlobalTheory.exists_algIndep_tuple_near c.F C.R (Om C.Z) σ φ₀ hφ₀
    (S ∪ Finset.univ.image s) (min ε δ) (lt_min hε hδ)
  let ρ : C.R →+* ℂ := P.comp (algebraMap C.R (Om C.Z))
  have hρ : ρ.comp (algebraMap c.F C.R) = σ := RingHom.ext fun a => RingHom.congr_fun hP a
  obtain ⟨h3, h4⟩ := hnear ρ hρ fun a ha =>
    (hPε a (Finset.mem_union_left _ ha)).trans_le (min_le_left _ _)
  have h5 : (fun i => ρ (s i)) ∈ B₁ := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm]
    exact (hPε (s i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans_le
      (min_le_right _ _))
  obtain ⟨x, t, ht⟩ := hloc _ h5
  have e₁ : ψ' (fun i => ρ (s i)) = (algOf P hP).comp C.R.val := AlgHom.ext fun a => by
    have := hψ' _ h3 a
    rw [h4] at this
    exact this
  obtain ⟨w, hw⟩ := hL.bc _ _ (algOf P hP) (genFr h C.Z)
  obtain ⟨w', hw'⟩ := hL.bc _ _ (algOf P hP) C.yg
  have e₂ : w' = z fun i => ρ (s i) := huniq _ _ _ (PullbackSections.frMap_trans _ _ C.gen hw') (e₁ ▸ hz _)
  have hbw := GlobalTheory.SupGeneric.frBor_of_frMap _ C.bor hw hw'
  rw [e₂] at hbw
  exact ⟨C.Z, algOf P hP, w, x, _, hw, hmul _ _ _ _ _ ht (hinv _ _ _ hbw)⟩
end Free
end GlobalTheory.CompModel
end
end
section
noncomputable section
namespace GlobalTheory.CompModel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
set_option synthInstance.maxHeartbeats 400000
theorem comp_read_on_model : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → (∀ Z : Comp (T.Q.Xo j) T.Q.c, ∃ k : (T.U j σ).Comp, ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u), evC hG Z F.1 = 0 ↔ ∀ x ∈ ((T.U j σ).X k).dom, rdU (T.U j σ) F.1 k x = 0) ∧ ∀ k : (T.U j σ).Comp, ∃ Z : Comp (T.Q.Xo j) T.Q.c, ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u), evC hG Z F.1 = 0 ↔ ∀ x ∈ ((T.U j σ).X k).dom, rdU (T.U j σ) F.1 k x = 0 := by
  intro D T h j hj hG σ hσ
  have hU : Formalism.L2.PjFree.IsUnf (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) := h.unf j hj σ hσ
  have hs : ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u),
      (F.1 : T.R j) ∈ sec (T.Q.Xo j) T.Q.c (wtA u) u.n := fun u F =>
    cusp_le_sec (T.Q.Xo j) T.Q.c (T.U j) (wtA u) u.n (cutR_le T.C j u F.2)
  refine ⟨fun Z => ?_, fun k => ?_⟩
  · obtain ⟨k, hk⟩ := exists_model _ hU hG Z
    exact ⟨k, fun u F => evC_eq_zero_iff hU hk (hs u F)⟩
  · obtain ⟨Z, hk⟩ := exists_comp _ hσ hU hG k
    exact ⟨Z, fun u F => evC_eq_zero_iff hU hk (hs u F)⟩
end GlobalTheory.CompModel
end
end
section
noncomputable section
namespace GlobalTheory.BigTrdeg
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.BigRec
set_option synthInstance.maxHeartbeats 400000
theorem trdeg_ratios_record : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (c : ℝ) (large₂ : SizeData₂ D) (CK C1 A1 h0 : ℝ) (Tn nP nW : ℕ), SetC large₂ (recPlus h j hj) CK C1 A1 ka wL wF Tn nP nW h0 → NoCommonZero (T.Q.Xo j) T.Q.c (fun i => (G.w i).1) → (j < D.R.m → 0 < G.iet ∧ (recPlus h j hj).NonZeroComp _ G.et ∧ ∃ σ, GoodEmb T.Q.c σ ∧ PhRec h j σ G.w G.iet G.et c) → 0 ≤ c → 2 * c * g0 D ≤ 1 → ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∃ k₀, evC hG Z (G.w k₀).1 ≠ 0 ∧ Algebra.trdeg T.Q.c.F (IntermediateField.adjoin T.Q.c.F (Set.range fun k => evC hG Z (G.w k).1 / evC hG Z (G.w k₀).1)) = WeightFamilies.dimY D j := by
  intro D T h j hj hG ka wL wF G c large₂ CK C1 A1 h0 Tn nP nW hS hN hrun hc hc2 Z
  by_cases hjm : j < D.R.m
  · obtain ⟨hiet, hnz, σ, hσ, hph⟩ := hrun hjm
    obtain ⟨k, hk⟩ := (GlobalTheory.CompModel.comp_read_on_model D T h j hj hG σ hσ).1 Z
    obtain ⟨hnd, -, hdomE, -⟩ :=
      GlobalTheory.RunWts.weights_of_run D T h j hj ka wL wF large₂ CK C1 A1 h0 Tn nP nW hS σ hσ k
    refine trdeg_of_ratiosFree h hj hG hσ G.w Z k hk hnd ?_
    obtain ⟨ph, -, hphla, hI2⟩ := hph k
    obtain ⟨x1, hx1⟩ := exists_mem_dom ((T.U j σ).X k)
    obtain ⟨i1, hi1⟩ := exists_rdU_ne_zero (T.U j σ) k hN x1 hx1
    have hg : evC hG Z (G.w i1).1 ≠ 0 := fun h0' => hi1 ((hk _ _).mp h0' x1 hx1)
    have het : evC hG Z G.et.1 ≠ 0 := evC_ne_zero_of_nonZeroComp h hj hG G.et hnz Z (G.w i1) hg
    have het0 : ∃ x ∈ ((T.U j σ).X k).dom, rdU (T.U j σ) G.et.1 k x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact het ((hk _ _).mpr hcon)
    have hr : 0 < g0 D := by
      have hr0 : 0 < D.R.r := by
        have h1 := D.R.two_le_m
        have h2 := D.R.m_add_three_le_k
        show 0 < D.R.k + D.R.m - 1
        omega
      unfold g0
      positivity
    have hac : ((G.iet * g0 D : ℕ) : ℝ) * c < (G.iet : ℝ) := by
      have hi : (0 : ℝ) < G.iet := by exact_mod_cast hiet
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc2 hi.le]
    exact ratiosFree_of_proper _ _ _ (G.iet * g0 D) (fun m => rdU (T.U j σ) (G.w m).1 k) (rdU (T.U j σ) G.et.1 k)
      (Nat.mul_pos hiet hr) (fun m => isSec_rd h hj hσ (G.w m) k) (exists_rdU_ne_zero _ k hN)
      (isSec_rd h hj hσ G.et k) het0 (hdomE G.iet hiet)
      (GlobalTheory.ProperFromMinimum.exists_compact _ _ _ _ _ _ _ _ _ _ _ ph hphla hI2 hac)
  · have hjm' : j = D.R.m := by
      unfold InR at hj
      omega
    have hσ := T.good_σ₀
    obtain ⟨k, hk⟩ := (GlobalTheory.CompModel.comp_read_on_model D T h j hj hG T.σ₀ hσ).1 Z
    obtain ⟨hnd, hdomL, -, hdef⟩ :=
      GlobalTheory.RunWts.weights_of_run D T h j hj ka wL wF large₂ CK C1 A1 h0 Tn nP nW hS T.σ₀ hσ k
    refine trdeg_of_ratiosFree h hj hG hσ G.w Z k hk hnd ?_
    exact ratiosFree_of_definite _ _ (fun m => rdU (T.U j T.σ₀) (G.w m).1 k)
      (fun m => isSec_rd h hj hσ (G.w m) k) (exists_rdU_ne_zero _ k hN) hdomL (hdef hjm')
end GlobalTheory.BigTrdeg
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.transcendenceDegree_ratios_cuspForms_components : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (c : ℝ) (large₂ : SizeData₂ D) (CK C1 A1 h0 : ℝ) (Tn nP nW : ℕ), SetC large₂ (recPlus h j hj) CK C1 A1 ka wL wF Tn nP nW h0 → NoCommonZero (T.Q.Xo j) T.Q.c (fun i => (G.w i).1) → (j < D.R.m → 0 < G.iet ∧ (recPlus h j hj).NonZeroComp _ G.et ∧ ∃ σ, GoodEmb T.Q.c σ ∧ PhRec h j σ G.w G.iet G.et c) → 0 ≤ c → 2 * c * g0 D ≤ 1 → ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∃ k₀, evC hG Z (G.w k₀).1 ≠ 0 ∧ Algebra.trdeg T.Q.c.F (IntermediateField.adjoin T.Q.c.F (Set.range fun k => evC hG Z (G.w k).1 / evC hG Z (G.w k₀).1)) = WeightFamilies.dimY D j := by
  first | exact @GlobalTheory.BigTrdeg.trdeg_ratios_record | exact GlobalTheory.BigTrdeg.trdeg_ratios_record | (intros; apply GlobalTheory.BigTrdeg.trdeg_ratios_record <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
noncomputable section
namespace GlobalTheory.BigRec
set_option synthInstance.maxHeartbeats 400000
theorem bigAt_record : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (c : ℝ) (large₂ : SizeData₂ D) (CK C1 A1 h0 : ℝ) (Tn nP nW : ℕ), SetC large₂ (recPlus h j hj) CK C1 A1 ka wL wF Tn nP nW h0 → NoCommonZero (T.Q.Xo j) T.Q.c (fun i => (G.w i).1) → (j < D.R.m → 0 < G.iet ∧ (recPlus h j hj).NonZeroComp _ G.et ∧ ∃ σ, GoodEmb T.Q.c σ ∧ PhRec h j σ G.w G.iet G.et c) → 0 ≤ c → 2 * c * g0 D ≤ 1 → (j < D.R.m → ∃ w1 : WeightFamilies.Wt D j, IsDoubledWeightWithShift wL w1 nW ∧ ∃ th : (recB h.toLawsCore).Cusp j w1, (recPlus h j hj).NonZeroComp w1 th) → BigAt h j hj hG G := by
  intro D T h j hj hG ka wL wF G c large₂ CK C1 A1 h0 Tn nP nW hS hN hE hc hcg _
  exact ⟨hN, GlobalTheory.T.transcendenceDegree_ratios_cuspForms_components D T h j hj hG ka wL wF G c large₂ CK C1 A1 h0 Tn nP nW hS hN hE hc hcg⟩
end GlobalTheory.BigRec
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (c : ℝ) (large₂ : SizeData₂ D) (CK C1 A1 h0 : ℝ) (Tn nP nW : ℕ), SetC large₂ (recPlus h j hj) CK C1 A1 ka wL wF Tn nP nW h0 → NoCommonZero (T.Q.Xo j) T.Q.c (fun i => (G.w i).1) → (j < D.R.m → 0 < G.iet ∧ (recPlus h j hj).NonZeroComp _ G.et ∧ ∃ σ, GoodEmb T.Q.c σ ∧ PhRec h j σ G.w G.iet G.et c) → 0 ≤ c → 2 * c * g0 D ≤ 1 → (j < D.R.m → ∃ w1 : WeightFamilies.Wt D j, IsDoubledWeightWithShift wL w1 nW ∧ ∃ th : (recB h.toLawsCore).Cusp j w1, (recPlus h j hj).NonZeroComp w1 th) → BigAt h j hj hG G := by
  first | exact @GlobalTheory.BigRec.bigAt_record | exact GlobalTheory.BigRec.bigAt_record | (intros; apply GlobalTheory.BigRec.bigAt_record <;> assumption)
