-- Prove2me | solution 1 for GlobalTheory.CharsDesc.chars_subset_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:34:21.306432+00:00
-- url     : https://prove2.me/submissions/bb414061-b6fd-42ab-a2d0-aa3cc21098d3

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentCharactersEqAndFrobeniusStableStatement
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatumStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturalityStatement
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirectStatement
import Definitions.hex_2c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisTensorLatticeEquivPeriodRingStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_ac.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement
import Definitions.hex_33.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersSubsetTameType
import Theorems.hex_58.hex_f3.Thm_GlobalTheory_CharsDesc_toBcris_inj
import Theorems.hex_23.hex_8c.Thm_GlobalTheory_CharsDesc_xi_mem_MMl
import Theorems.hex_db.hex_11.Thm_GlobalTheory_CharsDesc_actD_single
import Theorems.hex_2e.hex_13.Thm_GlobalTheory_CharsDesc_jB_smul
import Theorems.hex_1f.hex_d1.Thm_GlobalTheory_CharsDesc_smul_eq_algebraMap_smul
import Theorems.hex_6c.hex_fd.Thm_GlobalTheory_CharsDesc_mem_Dcris_res
import Theorems.hex_2d.hex_22.Thm_Formalism_FG_ShiftFEAux_pow_inj
import Theorems.hex_96.hex_8e.Thm_Formalism_L2_Th1_D_KernelCokernelKilling_pow_inj
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_BK_Descent_act_xi
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_65.hex_a0.Thm_GlobalTheory_T_embeddingProductSeriesToTensorBcris_injective_finExt
import Theorems.hex_11.hex_8b.Thm_GlobalTheory_T_exists_bcrisTensorLattice_equiv_periodRing
import Theorems.hex_c5.hex_df.Thm_GlobalTheory_T_galois_eq_mul_kisinInf_tameSemidirect
import Theorems.hex_aa.hex_67.Thm_GlobalTheory_T_kisinInfGalois_acts_through_descentDatum
import Theorems.hex_3f.hex_f8.Thm_GlobalTheory_T_tameDescent_characters_eq_and_frobenius_stable
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.CharsDesc
namespace GlobalTheory.CharsDesc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a], l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (T : QLat LL) (I : Ident (thetaW a LL) ϖ P T) (jB : (ι → OB l ↥(OL LL)) ≃ₗ[OB l ↥(OL LL)] TW (OB l ↥(OL LL)) T) (Δ : Descent P) (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → IsCrisCmp I jB → IsHoriz (thetaW a LL) ϖ (sQ l) P jB → IsGalDesc (sQ l) I Δ → ∀ Sig : Finset (ZMod e), TameType a ϖ Pl T Sig → ∀ τ, Δ.chars τ ⊆ (Sig : Set (ZMod e)) := by
  intro l _ a e _ _ ϖ LL _ _ _ ι _ _ P T I jB Δ Pl AI hStd hCmp hHor hDesc Sig hType τ c hc
  have hc0 : c ∈ Δ.chars 0 := by
    rw [← (GlobalTheory.T.tameDescent_characters_eq_and_frobenius_stable _ _ l e a ι P Δ).1 τ 0]; exact hc
  obtain ⟨d, hd0, hdc⟩ := hc0

  obtain ⟨ζ, hζ⟩ := TameDescentExponentData.prim (K := ↥LL.1) (l := l) (e := e) (a := a)
  obtain ⟨ζu, hζu⟩ : ∃ ζu : rootsOfUnity e ↥LL.1, (((ζu : (↥LL.1)ˣ) : ↥LL.1)) = ζ := ⟨hζ.toRootsOfUnity, rfl⟩
  have I8 := GlobalTheory.T.galois_eq_mul_kisinInf_tameSemidirect l a e ϖ LL
  obtain ⟨k, -, hkc⟩ := I8.2.2.1 (TameGal.inertia ζu)
  obtain ⟨k', hk'I, hk'c, hk'π⟩ := I8.2.2.2.2.2.2 k ζu hkc
  classical
  obtain ⟨d', hd'_def⟩ : ∃ d' : P.D, d' = Pi.single 0 (d 0) := ⟨_, rfl⟩
  have hd'0 : d' ≠ 0 := by
    intro h; apply hd0; have := congrFun h 0; rw [hd'_def, Pi.single_eq_same] at this; exact this
  have hact' : Δ.actD (TameGal.inertia ζu) d' = (ζ ^ c.val) • d' := by
    rw [hd'_def, actD_single, hdc ζu, TameGal.root_inertia_zero, hζu, Pi.single_smul]
  have hm := xi_mem_MMl P d'
  obtain ⟨σ, hσ_def⟩ : ∃ σ : P.MMl, σ = ⟨P.xi d', hm⟩ := ⟨_, rfl⟩
  have hnorm : ‖ζ ^ c.val‖ ≤ 1 := by
    have h1 : ‖ζ‖ = 1 := by
      have h := congrArg norm hζ.pow_eq_one
      rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne e)).1 h
    rw [norm_pow, h1, one_pow]
  obtain ⟨o, ho⟩ := (IsUnitBall.mem_range_iff (O := ↥(OL LL)) (ζ ^ c.val)).2 hnorm
  have hσ' : (o • σ).1 = Δ.act (TameGal.inertia ζu) σ.1 := by
    rw [hσ_def, Descent.act_xi, hact', map_smul, Submodule.coe_smul_of_tower, ← ho, algebraMap_smul]
  have hA := GlobalTheory.T.kisinInfGalois_acts_through_descentDatum l a e ↥(OL LL) ↥LL.1 (thetaW a LL) ϖ ι P T I jB Δ hCmp hDesc k'
    (TameGal.inertia ζu) hk'c σ (o • σ) hσ'
  obtain ⟨β, -, hβ2, -, -⟩ := GlobalTheory.T.exists_bcrisTensorLattice_equiv_periodRing l LL T Pl AI hStd
  obtain ⟨x, hx_def⟩ : ∃ x, x = β (jB (toBcris (thetaW a LL) ϖ P σ)) := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [hx_def, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h
    have h2 : σ = 0 := toBcris_inj (thetaW a LL) ϖ P (GlobalTheory.T.embeddingProductSeriesToTensorBcris_injective_finExt l a e LL (thetaW a LL) ϖ)
      (h.trans (map_zero _).symm)
    apply hd'0
    have h3 : P.xi d' = 0 := by rw [hσ_def] at h2; exact congrArg Subtype.val h2
    have h4 := congrArg red h3
    rwa [PhiMod.red_xi, map_zero] at h4
  have hxD : x ∈ Dcris (Pl.PD (ϖ.field a)) (resF T (ϖ.field a)).ρ := by
    refine mem_Dcris_res T Pl (ϖ.field a) x fun g => ?_
    have e := hβ2 (inclG (ϖ.field a) g) (jB (toBcris (thetaW a LL) ϖ P σ))
    have e' : actB (sQ l) T (inclG (ϖ.field a) g) (jB (toBcris (thetaW a LL) ϖ P σ)) =
        jB (toBcris (thetaW a LL) ϖ P σ) := by
      subst hσ_def; exact hHor (inclG (ϖ.field a) g) g.2 d' hm
    rw [e'] at e
    subst hx_def; exact e.symm
  have hA' : actB (sQ l) T k' (jB (toBcris (thetaW a LL) ϖ P σ)) =
      jB (toBcris (thetaW a LL) ϖ P (o • σ)) := hA
  have hact : (actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ k' : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] Pl.R.B)) x =
      (ζ ^ c.val) • x := by
    have e1 := (hβ2 k' (jB (toBcris (thetaW a LL) ϖ P σ))).symm
    have e6 := congrArg β hA'
    have e2 : toBcris (thetaW a LL) ϖ P (o • σ) = o • toBcris (thetaW a LL) ϖ P σ := map_smul _ _ _
    have e3 : jB (o • toBcris (thetaW a LL) ϖ P σ) = o • jB (toBcris (thetaW a LL) ϖ P σ) :=
      jB_smul jB o _
    have e4 : β (jB (toBcris (thetaW a LL) ϖ P (o • σ))) = o • β (jB (toBcris (thetaW a LL) ϖ P σ)) :=
      (congrArg (fun v => β (jB v)) e2).trans ((congrArg β e3).trans (β.map_smul o _))
    subst hx_def
    refine e1.trans (e6.trans (e4.trans ?_))
    exact (smul_eq_algebraMap_smul T Pl o _).trans
      (congrArg (fun s : ↥LL.1 => s • β (jB (toBcris (thetaW a LL) ϖ P σ))) ho)
  have hk'π' : ((ζ : ↥LL.1) : Om l) * ϖ.seq 0 = (k' : GQ l) (ϖ.seq 0) := by rw [← hζu]; exact hk'π
  have hT := hType k' hk'I ζ hk'π' x hxD
  have hev : Module.End.HasEigenvector
      (actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ k' : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] Pl.R.B)) (ζ ^ c.val) x :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hact, hx0⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev, smul_eq_zero] at hT
  rcases hT with hT | hT
  · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hT
    obtain ⟨c', hc', hcc⟩ := hT
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hcc
    have := hζ.pow_inj (ZMod.val_lt c) (ZMod.val_lt c') hcc
    rw [ZMod.val_injective e this]
    exact hc'
  · exact absurd hT hx0
end GlobalTheory.CharsDesc
