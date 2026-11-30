-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm.adapted_frame_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:58:15.551463+00:00
-- url     : https://prove2.me/submissions/38af94c2-6fff-432e-a676-d6ce27aed7a1

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_19.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivializationStatement
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChangeStatement
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTriangularRegularFrameChangeStatement
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacGMatEqOne
import Definitions.hex_ec.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBasesLinearIndependentSpan
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_c5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegree
import Theorems.hex_86.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsOm_map_transpose_inv
import Theorems.hex_31.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsOm_isUnit_det_rev
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsOm_isFrameAt_of_map
import Theorems.hex_8a.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsOm_forms_quotient
import Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFrameAt
import Theorems.hex_83.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_regAt
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVBOn_dual_and_bidual
import Theorems.hex_42.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Lat_restrict_isVBOn
import Theorems.hex_db.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_DetG_det_genU
import Theorems.hex_db.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_DetG_omBlock_gMat
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenBases_inO_injective
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ce.hex_e6.Thm_GlobalTheory_T_exists_local_twist_trivialization
import Theorems.hex_57.hex_03.Thm_GlobalTheory_T_exists_reversed_triangular_frame_change
import Theorems.hex_f9.hex_97.Thm_GlobalTheory_T_exists_triangular_regular_frame_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 4000000 in
private theorem linearIndependent_of_dual_pairing {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W] {r : ℕ}
    (B : Fin r → Module.Dual Ω W) (v : Fin r → W) (hBv : ∀ a b, B a (v b) = if a = b then 1 else 0) :
    LinearIndependent Ω v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h1 := congrArg (B a) hg
  simp only [map_sum, map_smul, hBv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_zero] at h1
  exact h1
set_option maxHeartbeats 4000000 in
private theorem isFrameAt_of_dual_basis {X : Scheme.{0}} {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W]
    [FiniteDimensional Ω W] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (L : Lat ξ W) (p : Cpt ξ) {r : ℕ}
    (hr : Module.finrank Ω W = r)
    (hmem : ∀ e : W, e ∈ L p ↔ ∀ w ∈ L.dual p, w e ∈ regAt ξ p)
    (B : Fin r → Module.Dual Ω W) (hB : L.dual p = Submodule.span (regAt ξ p) (Set.range B))
    (v : Fin r → W) (hBv : ∀ a b, B a (v b) = if a = b then 1 else 0) : L.IsFrameAt v p := by
  classical
  have hli := linearIndependent_of_dual_pairing B v hBv
  have hBmem : ∀ a, B a ∈ L.dual p := fun a => by rw [hB]; exact Submodule.subset_span ⟨a, rfl⟩
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · intro e he
    have hc : ∀ a, B a e ∈ regAt ξ p := fun a => (hmem e).1 he _ (hBmem a)
    have htop : Submodule.span Ω (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hr])
    obtain ⟨bv, hbv⟩ : ∃ bv : Module.Basis (Fin r) Ω W, ⇑bv = v :=
      ⟨Module.Basis.mk hli htop.ge, Module.Basis.coe_mk _ _⟩
    have hs := bv.sum_repr e
    rw [hbv] at hs
    have hco : ∀ b, bv.repr e b = B b e := by
      intro b
      conv_rhs => rw [← hs]
      simp only [map_sum, map_smul, hBv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [← hs]
    refine Submodule.sum_mem _ fun b _ => ?_
    have e1 : bv.repr e b • v b = (⟨B b e, hc b⟩ : regAt ξ p) • v b := by rw [hco]; rfl
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine (hmem (v b)).2 fun w hw => ?_
    rw [hB] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hBv]
      split_ifs
      · exact (regAt ξ p).one_mem
      · exact (regAt ξ p).zero_mem
    | zero => rw [LinearMap.zero_apply]; exact (regAt ξ p).zero_mem
    | add x y _ _ hx hy => rw [LinearMap.add_apply]; exact (regAt ξ p).add_mem hx hy
    | smul a x _ hx => rw [LinearMap.smul_apply]; exact (regAt ξ p).mul_mem a.2 hx
end GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)), FormsOK 𝔐 bW bO m φ → ∀ (𝔐' : HodgeCpt Y S (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) (pr : 𝔐'.X ⟶ 𝔐.X) (j : 𝔐.Li →+ 𝔐'.Li) (Fl : 𝔐'.Flag), HodgeOver 𝔐' 𝔐 pr (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) j → (∀ s, 𝔐'.V s = (𝔐.V s).pull 𝔐'.ξ pr j) → ColFlags 𝔐 bW bO j Fl → ∀ (τ : CMType H) (p' : Cpt 𝔐'.ξ) (hp : genPt 𝔐.ξ ⤳ pr p'.1) (c₁ : ∀ k, J₀ k), InChart 𝔐.ξ (seg x₀) c₁ ⟨pr p'.1, hp⟩ → ∃ (U : Matrix (Fin (rk (CMType H) D.p D.q (.inr τ))) (Fin (rk (CMType H) D.p D.q (.inr τ))) (GenField Ω (rk (CMType H) D.p D.q))) (C : Matrix (Fin (rk (CMType H) D.p D.q (.inr τ))) (Fin (n (.inr τ))) (GenField Ω (rk (CMType H) D.p D.q))), U.BlockTriangular id ∧ (∀ a b, (fMat (aOf 𝔐 bW bO φ) (.inr τ) * U) a b / algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (seg x₀ c₁ ^ m (.inr τ)) ∈ regAt 𝔐'.ξ p') ∧ (∀ a b, C a b ∈ regAt 𝔐'.ξ p') ∧ (∀ a b, ∑ k, C a k * ((fMat (aOf 𝔐 bW bO φ) (.inr τ) * U) k b / algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (seg x₀ c₁ ^ m (.inr τ))) = if a = b then 1 else 0) ∧ ∀ l : Fin D.q, ((𝔐'.V (.inr τ)).gr (Fl.b (.inr τ)) l.rev).IsGenAt p' (U l l)⁻¹ := by
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ hF 𝔐' pr j Fl hO hV hC τ p' hp c₁ hI
  unfold FormsOK at hF
  unfold HodgeOver at hO
  unfold ColFlags at hC
  obtain ⟨hd, -, -, hj, -⟩ := hO
  obtain ⟨T, C₀, hT, hfr, hreg, hC₀, hinv⟩ := GlobalTheory.T.exists_local_twist_trivialization 𝔐.X Ω 𝔐.ξ (EE 𝔐) (∀ k, J₀ k) (seg x₀)
    (LL 𝔐 (.inr τ)) (m (.inr τ)) _ (n (.inr τ)) (VV 𝔐 (.inr τ)) (φ (.inr τ)) (cc 𝔐 bW bO (.inr τ))
    (hF.2.2.1 _) (hF.1 _) (hF.2.1 _).1 (hF.2.1 _).2 ⟨pr p'.1, hp⟩ c₁ hI
  have e1 : colFrame (cc 𝔐 bW bO (.inr τ)) T = fun a => inO 𝔐 τ (colFrame (bO τ) T a) := by
    funext a
    simp only [colFrame, cc, map_sum, map_smul]
    rfl
  rw [e1] at hfr
  have hom : (omBundle 𝔐 τ).IsFrameAt (colFrame (bO τ) T) ⟨pr p'.1, hp⟩ :=
    isFrameAt_of_map (GenBases.inO_injective 𝔐 τ) hfr
  have hvb := 𝔐.vb (.inr τ)
  obtain ⟨hcVB, hcmap⟩ := Lat.restrict_isVBOn _ _ _ _ _ _ _ _ hvb
  have hbid := (Lat.isVBOn_dual_and_bidual _ _ _ _ _ _ _ hcVB).2 ⟨pr p'.1, hp⟩ (Set.mem_univ _)
  obtain ⟨U', hpU, b₀, hb₀span, hb₀fr⟩ := hcVB ⟨pr p'.1, hp⟩ (Set.mem_univ _)
  have hb₀ := (hb₀fr ⟨pr p'.1, hp⟩ (Set.mem_univ _) hpU).1
  have : FiniteDimensional Ω (𝔐.Vgen (.inr τ)) := Module.Finite.of_basis (Module.Basis.mk hb₀ hb₀span.ge)
  have hrank : Module.finrank Ω (𝔐.Vgen (.inr τ)) = D.q := by
    rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (bO τ), Fintype.card_fin]
  obtain ⟨v, hv⟩ : ∃ v : Fin (rk (CMType H) D.p D.q (.inr τ)) → 𝔐.Vgen (.inr τ), ∀ a b : Fin (rk (CMType H) D.p D.q (.inr τ)), bO τ a (v b) = if a = b then 1 else 0 := by
    refine ⟨fun b => (Module.evalEquiv Ω _).symm ((bO τ).dualBasis b), fun a b => ?_⟩
    simp only [Module.apply_evalEquiv_symm_apply]
    exact (bO τ).dualBasis_apply_self b a
  have hTt : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  have hBv : ∀ a b : Fin (rk (CMType H) D.p D.q (.inr τ)), colFrame (r := rk (CMType H) D.p D.q (.inr τ)) (bO τ) T a (colFrame v Tᵀ⁻¹ b) = if a = b then 1 else 0 := by
    intro a b
    have hm := congrFun (congrFun (Matrix.mul_nonsing_inv _ hTt) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at hm
    rw [← hm]
    simp only [colFrame, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hv, smul_eq_mul,
      Matrix.transpose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    try exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hLc := isFrameAt_of_dual_basis ((𝔐.V (.inr τ)).comap (𝔐.Vgen (.inr τ)).subtype) ⟨pr p'.1, hp⟩ hrank hbid
    (colFrame (bO τ) T) hom.2 (colFrame v Tᵀ⁻¹) hBv
  have hVfr : (𝔐.V (.inr τ)).IsFrameAt (fun k => ((colFrame v Tᵀ⁻¹ k : 𝔐.Vgen (.inr τ)) : 𝔐.Li))
      ⟨pr p'.1, hp⟩ := by
    refine ⟨hLc.1.map' _ (Submodule.ker_subtype _), ?_⟩
    have hc2 : ((𝔐.V (.inr τ)).comap (𝔐.Vgen (.inr τ)).subtype).map (𝔐.Vgen (.inr τ)).subtype ⟨pr p'.1, hp⟩ =
        𝔐.V (.inr τ) ⟨pr p'.1, hp⟩ := hcmap _ (Set.mem_univ _)
    rw [← hc2]
    unfold Lat.map
    rw [hLc.2, Submodule.map_span]
    congr 1
    ext x
    simp
    exact Iff.rfl
  have hpull := FlagPull.pull_isFrameAt hd hj p' hp hVfr
  rw [← hV (.inr τ)] at hpull
  have hcol : (fun k => j ((colFrame v Tᵀ⁻¹ k : 𝔐.Vgen (.inr τ)) : 𝔐.Li)) =
      colFrame (fun a => j (v a : 𝔐.Li)) ((Tᵀ⁻¹).map (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)))) := by
    funext k
    simp only [colFrame, Submodule.coe_sum, Submodule.coe_smul, map_sum, hj.1, Matrix.map_apply]
  rw [hcol, map_transpose_inv _ T hT] at hpull
  have hgdet : IsUnit (Matrix.of fun a b => (genU Ω (rk (CMType H) D.p D.q) (.inr τ))ᵀ⁻¹ a (Fin.rev b)).det := by
    apply isUnit_det_rev
    apply Matrix.isUnit_nonsing_inv_det
    rw [Matrix.det_transpose, DetG.det_genU]
    exact isUnit_one
  have hFl : Fl.b (.inr τ) = colFrame (fun a => j (v a : 𝔐.Li))
      (Matrix.of fun a b => (genU Ω (rk (CMType H) D.p D.q) (.inr τ))ᵀ⁻¹ a (Fin.rev b)) := by
    funext k
    rw [hC.2 τ v hv k, DetG.omBlock_gMat]
    rfl
  have hw : LinearIndependent (GenField Ω (rk (CMType H) D.p D.q)) (fun a => j (v a : 𝔐.Li)) :=
    hj.2 _ (fun a => (v a : 𝔐.Li)) ((linearIndependent_of_dual_pairing _ v hv).map' _ (Submodule.ker_subtype _))
  have hsub : (𝔐'.V (.inr τ)).IsFlagVBOn Set.univ (colFrame (fun a => j (v a : 𝔐.Li))
      (Matrix.of fun a b => (genU Ω (rk (CMType H) D.p D.q) (.inr τ))ᵀ⁻¹ a (Fin.rev b))) := by
    rw [← hFl]
    exact Fl.sub (.inr τ)
  obtain ⟨U₀, Rm, Rm', hU₀, hRm, hRm', hRR, hgU, hgr⟩ :=
    GlobalTheory.T.exists_triangular_regular_frame_change 𝔐'.X _ 𝔐'.ξ 𝔐'.Li (𝔐'.V (.inr τ)) _ (fun a => j (v a : 𝔐.Li)) _ _ p' hw hgdet hpull hsub
  have hTi : IsUnit (T.map (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)))).det := by
    have h := hT.map (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)))
    rw [RingHom.map_det] at h
    exact h
  obtain ⟨U₂, R₂, R₂', hU₂, hU₂d, hR₂, hR₂', hRR₂, hu⟩ :=
    GlobalTheory.T.exists_reversed_triangular_frame_change _ (regAt 𝔐'.ξ p') _ (genU Ω (rk (CMType H) D.p D.q) (.inr τ)) _ U₀ Rm Rm'
      (by rw [DetG.det_genU]; exact isUnit_one) hTi hU₀ (fun l => (hgr l).1) hRm hRm' hRR hgU
  obtain ⟨C, hC1, hC2, hC3⟩ := forms_quotient (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)))
    (regAt 𝔐.ξ ⟨pr p'.1, hp⟩) (regAt 𝔐'.ξ p') (fun a ha => LatModel.dominates_regAt hd p' hp ha)
    (aOf 𝔐 bW bO φ (.inr τ)) T C₀ (seg x₀ c₁ ^ m (.inr τ)) _ U₂ R₂ R₂' hreg hC₀ hinv hR₂ hR₂' hRR₂ hu
  refine ⟨U₂, C, hU₂, hC1, hC2, hC3, fun l => ?_⟩
  rw [hU₂d l, inv_inv, hFl]
  exact hgr l.rev
end GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
