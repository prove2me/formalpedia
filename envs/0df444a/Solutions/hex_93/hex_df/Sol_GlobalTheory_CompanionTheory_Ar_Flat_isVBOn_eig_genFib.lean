-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.isVBOn_eig_genFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:21:33.503131+00:00
-- url     : https://prove2.me/submissions/4666edc1-4749-444c-90e5-54fdc755892c

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Theorems.hex_f6.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_lat_stable
import Theorems.hex_50.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_lat_isVB_of_smooth
import Theorems.hex_06.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_inc_mem_regAt
import Theorems.hex_70.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_finrank_eigSp
import Theorems.hex_ec.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_linearIndependent_sigma
import Theorems.hex_42.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_isVBOn_eigSp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open EigVb
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ), (Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) → τ (H.rt : E) = H.rt0 → (Z.eig τ).IsVBOn Z.genFib D.p (eigSp Z.ρ (Z.inc.comp (tauIn c τ))) ∧ (Z.eig (ComplexEmbedding.conjugate τ)).IsVBOn Z.genFib D.q (eigSp Z.ρ (Z.inc.comp (tauIn c (ComplexEmbedding.conjugate τ)))) ∧ (∀ x ∈ Z.genFib, ∃ g : ℕ, ∃ b : Fin g → Z.V, Z.M.lat.IsFrameAt b x ∧ ∀ σ' : E →+* ℂ, ∃ S : Finset (Fin g), Z.eig σ' x = Submodule.span (regAt _ x) (b '' S)) ∧ Z.genFib.Nonempty := by
  rintro E _ _ _ H D l Xo c O _ β Y U Z τ ⟨hinj, -, hfr⟩ hτ
  classical
  haveI : CharZero Z.Ω := charZero_of_injective_ringHom Z.inc.injective
  let σ : (E →+* ℂ) → (𝓞 E →+* Z.Ω) := fun s => Z.inc.comp (tauIn c s)
  let φ : (E →+* ℂ) → (E →+* Z.Ω) := fun s => Z.inc.comp (Formalism.L2.Pj.embF c s)
  have hφ : Function.Injective φ := by
    intro s t h
    ext x
    have h1 := congrArg (fun m : E →+* Z.Ω => m x) h
    have h2 := Z.inc.injective h1
    exact congrArg (fun z : c.F => (z : ℂ)) h2
  have hσ : Function.Injective σ := by
    intro s t h
    refine hφ (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) ?_)
    exact h
  have hcard : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := Embeddings.card E ℂ
  have hVB : Z.M.lat.IsVBOn Z.genFib (Module.finrank Z.Ω Z.V) ⊤ := fun p _ => by
    obtain ⟨W, h, b, hb, hf⟩ := lat_isVB_of_smooth Y.t.semi.smooth Z.M p (Set.mem_univ _)
    exact ⟨W, h, b, hb, fun q _ hq => hf q (Set.mem_univ _) hq⟩
  have hst : ∀ p ∈ Z.genFib, ∀ a, ∀ e ∈ Z.M.lat p, Z.ρ a e ∈ Z.M.lat p := fun p _ a e he => by
    haveI := Y.t.act.hom a
    exact lat_stable Z.M _ (Z.ρ a) (Z.act a) p he
  have hreg : ∀ p ∈ Z.genFib, ∀ s a, σ s a ∈ regAt (Z.ξ₀ ≫ Y.j) p :=
    fun p hp s a => inc_mem_regAt Z hinj hfr p hp (tauIn c s a)
  have hdisc : ∀ p ∈ Z.genFib, unitAt (Z.ξ₀ ≫ Y.j) p ((discr E : ℤ) : Z.Ω) := by
    intro p hp
    have hmem := inc_mem_regAt Z hinj hfr p hp
    have e : ((discr E : ℤ) : Z.Ω) = Z.inc ((discr E : ℤ) : c.F) := by simp
    have h0 : ((discr E : ℤ) : c.F) ≠ 0 := Int.cast_ne_zero.2 (discr_ne_zero E)
    refine ⟨by rw [e]; exact (map_ne_zero _).2 h0, by rw [e]; exact hmem _, ?_⟩
    rw [e, ← map_inv₀]
    exact hmem _
  obtain ⟨hV, hsum⟩ := EigSplit.isVBOn_eigSp Y.X Z.Ω (Z.ξ₀ ≫ Y.j) Z.V E Z.ρ Z.M.lat Z.genFib _ (E →+* ℂ) σ Z.gen hσ
    hcard hVB hst hreg hdisc
  have hne : ComplexEmbedding.conjugate τ (H.rt : E) ≠ H.rt0 := by
    rw [ComplexEmbedding.conjugate_coe_eq, hτ]
    intro h
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
    have hsq := H.sqrt_neg_disc_sq
    rw [hr] at hsq
    have h1 : r ^ 2 = -(H.d : ℝ) := by exact_mod_cast hsq
    have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hV τ
    have hr : Module.finrank Z.Ω (eigSp Z.ρ (σ τ)) = D.p := (finrank_eigSp Z τ).trans (if_pos hτ)
    rw [hr] at h
    exact h
  · have h := hV (ComplexEmbedding.conjugate τ)
    have hr : Module.finrank Z.Ω (eigSp Z.ρ (σ (ComplexEmbedding.conjugate τ))) = D.q :=
      (finrank_eigSp Z _).trans (if_neg hne)
    rw [hr] at h
    exact h
  · intro x hx
    choose W hW b hb hfr' using fun s => hV s x hx
    have hfx : ∀ s, (Z.M.lat.inter (eigSp Z.ρ (σ s))).IsFrameAt (b s) x := fun s => hfr' s x hx (hW s)
    let e := Fintype.equivFin (Σ s, Fin (Module.finrank Z.Ω (eigSp Z.ρ (σ s))))
    let bb : Fin _ → Z.V := fun i => b (e.symm i).1 (e.symm i).2
    have hbe : ∀ s j, bb (e ⟨s, j⟩) = b s j := fun s j => by
      show b (e.symm (e ⟨s, j⟩)).1 (e.symm (e ⟨s, j⟩)).2 = _
      rw [e.symm_apply_apply]
    have hli : LinearIndependent Z.Ω bb := by
      have h1 := linearIndependent_sigma Z.ρ φ hφ b (fun s => (hfx s).1) (fun s i => by
        have h2 : b s i ∈ eigSp Z.ρ (σ s) := by
          rw [← hb s]
          exact Submodule.subset_span ⟨i, rfl⟩
        exact h2)
      exact h1.comp _ e.symm.injective
    have hlat : Z.M.lat x = Submodule.span (regAt _ x) (Set.range bb) := by
      rw [hsum x hx]
      apply le_antisymm
      · refine iSup_le fun s => ?_
        rw [(hfx s).2, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨e ⟨s, j⟩, hbe s j⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h1 : bb i ∈ (Z.M.lat.inter (eigSp Z.ρ (σ (e.symm i).1))) x := by
          rw [(hfx _).2]
          exact Submodule.subset_span ⟨_, rfl⟩
        exact (le_iSup (fun s => (Z.M.lat.inter (eigSp Z.ρ (σ s))) x) (e.symm i).1) h1
    refine ⟨_, bb, ⟨hli, hlat⟩, fun σ' => ⟨Finset.univ.filter (fun i => (e.symm i).1 = σ'), ?_⟩⟩
    have h1 : Z.eig σ' x = Submodule.span (regAt _ x) (Set.range (b σ')) := (hfx σ').2
    rw [h1]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e ⟨σ', j⟩, by simp, hbe σ' j⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨⟨s, j⟩, rfl⟩ := e.surjective i
      have hs : s = σ' := by simpa using hi
      subst hs
      exact ⟨j, (hbe s j).symm⟩
  · refine ⟨⟨genPt (Z.ξ₀ ≫ Y.j), specializes_rfl⟩, ?_⟩
    refine ⟨Y.jQ (Z.ξ₀ (IsLocalRing.closedPoint Z.Ω)), ?_⟩
    exact ((Scheme.Hom.comp_apply Z.ξ₀ (Y.jQ ≫ pullback.fst _ _) _).trans
      (Scheme.Hom.comp_apply Y.jQ (pullback.fst _ _) _)).symm
end GlobalTheory.CompanionTheory.Ar.Flat
