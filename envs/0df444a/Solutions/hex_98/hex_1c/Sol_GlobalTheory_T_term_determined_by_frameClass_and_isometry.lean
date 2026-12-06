-- Prove2me | solution 1 for GlobalTheory.T.term_determined_by_frameClass_and_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:20.235943+00:00
-- url     : https://prove2.me/submissions/dab9a1f0-45bc-4370-ba4b-893ad75ee570

import Mathlib
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_77.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometryStatement
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_03.hex_00.Thm_GlobalTheory_DegAsm_AdaptInv_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_DegAsm_FrameMove_main
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_86.hex_e7.Thm_GlobalTheory_IdNF_fe_of
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_IdNF_idNF_spec
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_LoopC_FrEqv_symm_mem_NLam
import Theorems.hex_b6.hex_c9.Thm_GlobalTheory_TypeAsm_FibProof_Ft_Xa
import Theorems.hex_9f.hex_b3.Thm_GlobalTheory_TypeAsm_FibProof_Ft_e
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_TypeAsm_FibProof_gmap_eq_smul
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_TypeAsm_FibProof_isom_of_B
import Theorems.hex_0c.hex_6e.Thm_GlobalTheory_TypeAsm_FibProof_line_e_le
import Theorems.hex_84.hex_90.Thm_GlobalTheory_TypeAsm_FibProof_line_z_le
import Theorems.hex_4a.hex_c5.Thm_GlobalTheory_TypeAsm_FibProof_mem_line
import Theorems.hex_79.hex_56.Thm_GlobalTheory_TypeAsm_FibProof_nlam_of_inN
import Theorems.hex_15.hex_79.Thm_GlobalTheory_TypeAsm_FibProof_spH_B
import Theorems.hex_bc.hex_02.Thm_GlobalTheory_TypeAsm_FibProof_stab_of_fix
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_TypeAsm_HostArith_dI_star
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_TypeAsm_HostArith_fDeg_eq
import Theorems.hex_42.hex_68.Thm_GlobalTheory_TypeAsm_HostArith_finrank_O
import Theorems.hex_bf.hex_df.Thm_GlobalTheory_TypeAsm_HostArith_finrank_eq
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_TypeAsm_HostArith_rank_VS
import Theorems.hex_32.hex_aa.Thm_GlobalTheory_TypeAsm_HostArith_two_le_gS
import Theorems.hex_0c.hex_bb.Thm_GlobalTheory_TypeAsm_HostArith_vInv_eq
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_TypeAsm_InjProof_B_sw
import Theorems.hex_b1.hex_4c.Thm_GlobalTheory_TypeAsm_InjProof_X_map
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_fix_X
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_TypeAsm_InjProof_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_TypeAsm_InjProof_isotropicSpan_first_le_framePairSpace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_TypeAsm_InjProof_isotropicSpan_second_le_framePairSpace
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_TypeAsm_InjProof_lastVector_first_mem_framePairSpace
import Theorems.hex_24.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_lastVector_second_mem_framePairSpace
import Theorems.hex_f7.hex_87.Thm_GlobalTheory_TypeAsm_InjProof_of_orth
import Theorems.hex_5f.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_orth_of
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_TypeAsm_eqC_holds
import Theorems.hex_e8.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_symm_6da755d1960d
import Theorems.hex_82.hex_e0.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_trans_64930ef628e1
import Theorems.hex_3d.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
import Theorems.hex_a0.hex_99.Thm_P2M_GlobalTheory_TypeAsm_FibProof_gmap_one__3fa06bdb08ac
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem absNorm_dI_eq_abs_discr_of_discr_eq_sq (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = |(NumberField.discr D.host.E : ℝ)| := by
  have := D.host.toHostAx.isCMField_hostE
  unfold dI
  rw [Ideal.absNorm_algebraMap, GlobalTheory.TypeAsm.HostArith.finrank_O,
    NumberField.absNorm_differentIdeal D.host.F (𝓞 D.host.F), hd]
  push_cast
  rw [abs_pow, Nat.cast_natAbs, Int.cast_abs]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem absNorm_dI (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = (2 * D.host.v) ^ (2 * D.R.f) := by
  rw [absNorm_dI_eq_abs_discr_of_discr_eq_sq D hd]
  have h2 := GlobalTheory.TypeAsm.HostArith.finrank_eq D
  have hf : (0 : ℝ) < ((2 * D.R.f : ℕ) : ℝ) := by
    rw [← h2]; exact_mod_cast Module.finrank_pos
  have hv : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
  rw [hv]
  unfold Formalism.BasicNotions.Host.rdE
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
    inv_mul_cancel₀ hf.ne', Real.rpow_one]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
namespace Formalism.HC
open Formalism.FrobeniusOrbits
namespace Frame
variable (φ : Frame)
end Frame
end Formalism.HC
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem one_le_host_v : 1 ≤ D.host.v := by
  have h := D.host.toHostAx.der.rd_sq_ge
  have ho : (1 : ℝ) ≤ D.R.toFrame.ord := by exact_mod_cast D.R.toFrame.ord_pos
  have hrd : D.host.rdE = D.host.toHostRaw.rd := rfl
  have hnn : 0 ≤ D.host.rdE := by unfold Formalism.BasicNotions.Host.rdE; positivity
  rw [← hrd] at h
  unfold Formalism.BasicNotions.Host.v
  nlinarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem dI_ne_bot (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) : dI D ≠ ⊥ := by
  intro h
  have h1 := absNorm_dI D hd
  rw [h, Ideal.absNorm_bot, Nat.cast_zero] at h1
  have hv := one_le_host_v D
  have : (0 : ℝ) < (2 * D.host.v) ^ (2 * D.R.f) := pow_pos (by linarith) _
  linarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem places : GlobalTheory.DegVol.IsPlaces (embS D) := by
  have := D.host.toHostAx.isCMField_hostE
  have : IsGalois ℚ D.host.E := D.host.toHostAx.hostE_isGalois
  have hcc : ∀ g : D.R.GG, (D.R.toFrame.cc * g).1.2 = - g.1.2 := by
    intro g
    simp [Formalism.HC.Frame.cc, Formalism.FrobeniusOrbits.c0]
  have hemb : ∀ (τ : D.what₂.Tau) (x : D.host.E),
      embS D τ x = D.host.φ₀ (D.host.gal.symm (D.eTau τ : D.R.GG) x) := fun _ _ => rfl
  have hconj : ∀ y : D.host.E, D.host.φ₀ (D.host.conj y) = starRingEnd ℂ (D.host.φ₀ y) :=
    fun y => D.host.toHostAx.conjE_apply _ y
  refine ⟨fun τ a => D.sp.cm.cmUnram.2.1 _ a, fun w => ?_⟩

  have key : ∀ τ₁ τ₂ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ₁) =
      NumberField.InfinitePlace.mk (embS D τ₂) → τ₁ = τ₂ := by
    intro τ₁ τ₂ h
    rw [NumberField.InfinitePlace.mk_eq_iff] at h
    have h1 := (D.eTau τ₁).2
    have h2 := (D.eTau τ₂).2
    rw [Formalism.HC.Frame.mem_Psi_iff] at h1 h2
    apply D.eTau.injective
    apply Subtype.ext
    apply D.host.gal.symm.injective
    rcases h with h | h
    · ext x
      apply D.host.φ₀.injective
      have := DFunLike.congr_fun h x
      rwa [hemb, hemb] at this
    · exfalso
      have heq : D.host.conj * D.host.gal.symm (D.eTau τ₁ : D.R.GG) =
          D.host.gal.symm (D.eTau τ₂ : D.R.GG) := by
        ext x
        apply D.host.φ₀.injective
        have := DFunLike.congr_fun h x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq, hemb, hemb] at this
        rw [AlgEquiv.mul_apply, hconj]
        exact this
      have h3 := congrArg (fun g : D.R.GG => g.1.2) (congrArg D.host.gal heq)
      simp only [map_mul, MulEquiv.apply_symm_apply] at h3
      rw [show D.host.gal D.host.conj = D.R.toFrame.cc from D.host.gal.apply_symm_apply _,
        hcc, h1, h2] at h3
      exact absurd h3 (by decide)

  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    D.host.φ₀ w.embedding (Subsingleton.elim _ _)
  have hwρ : ∀ x, D.host.φ₀ (σ.symm x) = w.embedding x := fun x => by rw [← hσ]; rfl
  have hex : ∃ τ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ) = w := by
    by_cases hgP : D.host.gal σ.symm ∈ D.R.Psi
    · refine ⟨D.eTau.symm ⟨_, hgP⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hgP⟩) = w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply]
        simp only [MulEquiv.symm_apply_apply]
        exact hwρ x
      rw [this, NumberField.InfinitePlace.mk_embedding]
    · have hg' : D.R.toFrame.cc * D.host.gal σ.symm ∈ D.R.Psi := by
        rw [Formalism.HC.Frame.mem_Psi_iff] at hgP ⊢
        rw [hcc]
        rcases Int.units_eq_one_or (D.host.gal σ.symm).1.2 with h | h
        · exact absurd h hgP
        · rw [h, neg_neg]
      refine ⟨D.eTau.symm ⟨_, hg'⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hg'⟩) = NumberField.ComplexEmbedding.conjugate w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
        simp only [map_mul, MulEquiv.symm_apply_apply, AlgEquiv.mul_apply]
        rw [show D.host.gal.symm D.R.toFrame.cc = D.host.conj from rfl, hconj, hwρ]
      rw [this, NumberField.InfinitePlace.mk_conjugate_eq, NumberField.InfinitePlace.mk_embedding]
  obtain ⟨τ, hτ⟩ := hex
  exact ⟨τ, hτ, fun τ' hτ' => key τ' τ (hτ'.trans hτ.symm)⟩
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem card_Tau_eq_f : Fintype.card D.what₂.Tau = D.R.f := by
  have hP := (HostArith.places D).2
  have hb : Function.Bijective (fun τ => NumberField.InfinitePlace.mk (embS D τ)) :=
    ⟨fun a b h => (hP _).unique h rfl, fun w => (hP w).exists⟩
  rw [Fintype.card_of_bijective hb]
  exact HostArith.fDeg_eq D
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem hostC : HostC := by
  intro D large₂ hStd
  obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hK⟩ := hStd
  obtain ⟨⟨-, hD0, -⟩, -⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, hsplit, -⟩ := hD0
  have hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2 := D.host.toHostAx.der.discr_sq
  exact ⟨D.sp.cm.cmUnram, HostArith.places D, HostArith.vInv_eq D, HostArith.one_le_host_v D,
    HostArith.fDeg_eq D, HostArith.card_Tau_eq_f D, HostArith.finrank_eq D, HostArith.dI_ne_bot D hd,
    HostArith.dI_star D, HostArith.absNorm_dI D hd, HostArith.rank_VS D, HostArith.two_le_gS D,
    fun u => ⟨(D.mem u).A.T_prime, (hsplit u).1⟩⟩
end GlobalTheory.TypeAsm
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryHostFieldArithmeticConditions : GlobalTheory.TypeAsm.HostC := by
  first | exact @GlobalTheory.TypeAsm.hostC | exact GlobalTheory.TypeAsm.hostC | (intros; apply GlobalTheory.TypeAsm.hostC <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
namespace GlobalTheory.IdNF
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem idNFC_holds : GlobalTheory.TypeAsm.IdNFC := by
  intro D large₂ X Y u hStd Λ hΛ
  obtain ⟨-, -, -, -, -, -, -, hne, hstar, -⟩ := GlobalTheory.T.unitaryHostFieldArithmeticConditions D large₂ hStd
  have hpos : 0 < (D.mem u).A.T := (D.mem u).A.T_prime.pos
  have hP := Formalism.MainNotions.LatticeGluingRadicals.p_posX D _ hpos (Formalism.MainNotions.S.lf D (X.Fu u))
  by_cases h0 : Λ = (Formalism.MainNotions.S.VS D).L0
  · have hfe : ∀ a b, (Formalism.MainNotions.S.VS D).hT (X.fY a) ((X.Fu u).e b) = if a = b then 1 else 0 := by
      rw [X.Fu_e]; exact fe_of X.ef
    have hLe : ∀ x ∈ X.Lb, ∀ a, (Formalism.MainNotions.S.VS D).hT ((X.Fu u).e a) x = 0 := by
      rw [X.Fu_e]; exact fun x hx a => (X.Lb_perp x hx a).1
    have hLf : ∀ x ∈ X.Lb, ∀ a, (Formalism.MainNotions.S.VS D).hT (X.fY a) x = 0 := fun x hx a => (X.Lb_perp x hx a).2
    have hz : (X.Fu u).z ∈ X.Lb := by rw [X.flagZVector]; exact X.zu_Lb u
    have hsplit : Λ = Formalism.L2.SG.Saturated.latSpan (aaF (GlobalTheory.TypeAsm.dI D)) (X.Fu u).e ⊔ X.Lb ⊔
        Formalism.L2.SG.Saturated.latSpan (fun a => (aaF (GlobalTheory.TypeAsm.dI D) a)⁻¹) X.fY := by
      rw [h0, X.Fu_e]; exact X.Lam_split
    have hfix := X.Fu_fixed u
    have hprim : ∀ c : D.host.E, c • (X.Fu u).z ∈ Formalism.MainNotions.S.Lat.Lsub Λ
        (⟨X.Fu u, (X.Fu u).z⟩ : Formalism.MainNotions.S.Lat.LFlag (Formalism.MainNotions.S.VS D) D.R.rS _) → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
      intro c hc
      rw [h0] at hc
      exact hfix.2.2.2.2 c hc
    obtain ⟨hterm, href⟩ := idNF_spec (X.Fu u) (GlobalTheory.TypeAsm.tu_ne D u) (GlobalTheory.TypeAsm.dI D) hne hstar hP X.fY X.ff hfe
      Λ X.Lb hLe hLf hz hsplit (h0 ▸ (Formalism.MainNotions.S.VS D).standardTuple_isLattice) (h0 ▸ (Formalism.MainNotions.S.VS D).baseLattice_isUnimodular) hprim _
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, hterm, href, fun _ => rfl⟩
  · have hrow := hΛ.resolve_right h0
    obtain ⟨f, L, hff, hef, hL, hz, hsplit⟩ := Y.split u Λ hrow
    have hfix := ((Y.rowsOK u).1 Λ hrow).2.1
    obtain ⟨hterm, href⟩ := idNF_spec (X.Fu u) (GlobalTheory.TypeAsm.tu_ne D u) (GlobalTheory.TypeAsm.dI D) hne hstar hP f hff (fe_of hef)
      Λ L (fun x hx a => (hL x hx a).1) (fun x hx a => (hL x hx a).2) hz hsplit hfix.1 hfix.2.1 hfix.2.2.2.2 _
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, hterm, href, fun h => absurd h h0⟩
end D7
end GlobalTheory.IdNF
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fixedFrameSelfNormalFormExists_proof : GlobalTheory.TypeAsm.IdNFC := by
  first | exact @GlobalTheory.IdNF.idNFC_holds | exact GlobalTheory.IdNF.idNFC_holds | (intros; apply GlobalTheory.IdNF.idNFC_holds <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm.FibProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem fibC : FibC := by
  intro D large₂ X Y u hStd t₁ t₂ hlam hEq
  obtain ⟨n₀, hnN, hnΛ, hnG⟩ := hEq

  have hi₁ : t₁.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t₁.rep.2.2.1
  have hi₂ : t₂.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t₂.rep.2.2.1
  have hin : n₀ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := isom_of_B hnN.1
  have hg₁ : t₁.lin • t₁.lam' = t₂.lam := by
    rw [← gmap_eq_smul, ← hlam]
    exact t₁.rep.2.2.2.1
  have hg₂ : t₂.lin • t₂.lam' = t₂.lam := by
    rw [← gmap_eq_smul]
    exact t₂.rep.2.2.2.1
  have hnΛ' : n₀ • t₂.lam = t₂.lam := hlam ▸ hnΛ

  obtain ⟨g, hg⟩ : ∃ g : (VS D).V ≃ₗ[D.host.E] (VS D).V, g = t₂.lin⁻¹ * n₀ * t₁.lin := ⟨_, rfl⟩
  have hgi : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := hg ▸ mul_mem (mul_mem (inv_mem hi₂) hin) hi₁
  have hgB : ∀ x y, (HV D).B (g x) (g y) = (HV D).B x y := fun x y => by
    rw [spH_B, spH_B]
    exact hgi y x
  have hgl : g • t₁.lam' = t₂.lam' := by
    rw [hg, mul_smul, mul_smul, hg₁, hnΛ', ← hg₂, inv_smul_smul]
  have hgmem : ∀ x ∈ t₁.lam', g x ∈ t₂.lam' := fun x hx => by
    have h := Submodule.smul_mem_pointwise_smul x g t₁.lam' hx
    rw [hgl] at h
    exact h

  let G : Formalism.HermitianLatticeCounting.S6.FlagD (HV D) D.R.rS := mapD (F0 X u) g hgB
  have hSG : GlobalTheory.DegAsm.SameGr (F0 X u) G := by
    intro a
    have h := hnG a
    rw [Ft_e, Ft_e, Ft_Xa, Submodule.mem_map_equiv, map_sub, LinearEquiv.symm_apply_apply] at h
    show g ((F0 X u).e a) - (F0 X u).e a ∈ (F0 X u).Xa a.val
    rw [hg]
    exact h

  obtain ⟨N₁, hF₁, -, -, -, hd₁, -, hRef₁, -⟩ := GlobalTheory.T.fixedFrameSelfNormalFormExists_proof D large₂ X Y u hStd t₁.lam' (Or.inl t₁.mem')
  obtain ⟨N₂, hF₂, -, -, -, hd₂, hTm₂, hRef₂, -⟩ := GlobalTheory.T.fixedFrameSelfNormalFormExists_proof D large₂ X Y u hStd t₂.lam' (Or.inl t₂.mem')
  have hP₁ : N₁.P0 ≤ t₁.lam' :=
    (show N₁.P0 ≤ N₁.Ref (GlobalTheory.HermLat.latL N₁.F N₁.F' t₁.lam') from le_sup_left).trans hRef₁.le
  have hP₂ : N₂.P0 ≤ t₂.lam' :=
    (show N₂.P0 ≤ N₂.Ref (GlobalTheory.HermLat.latL N₂.F N₂.F' t₂.lam') from le_sup_left).trans hRef₂.le
  have haa : ∀ a, N₂.aa a = N₁.aa a := fun a => by
    simp only [GlobalTheory.DegCnt.NF.aa, hd₁, hd₂]
  have he₁ : ∀ a : Fin D.R.rS, ∀ s ∈ N₂.aa a, s • (F0 X u).e a.castSucc ∈ t₁.lam' := by
    intro a s hs
    have h := hP₁ (line_e_le N₁ a (mem_line (v := N₁.F.e a.castSucc) ((haa a) ▸ hs)))
    rwa [hF₁] at h
  have he₂ : ∀ a : Fin D.R.rS, ∀ s ∈ N₂.aa a, s • (F0 X u).e a.castSucc ∈ t₂.lam' := by
    intro a s hs
    have h := hP₂ (line_e_le N₂ a (mem_line (v := N₂.F.e a.castSucc) hs))
    rwa [hF₂] at h
  have hone : (1 : D.host.E) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := Submodule.mem_one.mpr ⟨1, map_one _⟩
  have hz₁ : (F0 X u).z ∈ t₁.lam' := by
    have h := hP₁ (line_z_le N₁ (mem_line (v := N₁.F.z) hone))
    rwa [one_smul, hF₁] at h
  have hz₂ : (F0 X u).z ∈ t₂.lam' := by
    have h := hP₂ (line_z_le N₂ (mem_line (v := N₂.F.z) hone))
    rwa [one_smul, hF₂] at h
  have hU₂ : GlobalTheory.HermLat.IsUnimod (HV D) t₂.lam' := hTm₂.1.1
  have hFr₂ : GlobalTheory.HermLat.IsFrame (F0 X u) t₂.lam' N₂.aa := hF₂ ▸ hTm₂.1.2.1
  have hint : ∀ a, ∀ s ∈ N₂.aa a, s • (F0 X u).e a.castSucc ∈ t₂.lam' ∧ s • G.e a.castSucc ∈ t₂.lam' := by
    intro a s hs
    refine ⟨he₂ a s hs, ?_⟩
    have h := hgmem _ (he₁ a s hs)
    rw [map_smul] at h
    exact h
  have hGz : G.z ∈ t₂.lam' := hgmem _ hz₁

  have hK := (GlobalTheory.T.unitaryHostFieldArithmeticConditions D large₂ hStd).1
  obtain ⟨m, hmN, hmΛ, hmE⟩ := GlobalTheory.DegAsm.FrameMove.main D.host.E (VS D).V (HV D) hK D.R.rS (F0 X u) G N₂.aa
    t₂.lam' hU₂ hFr₂ hSG rfl hint hz₂ hGz

  have hai : g⁻¹ * m ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem (inv_mem hgi) (isom_of_B hmN.1)
  have hafix : ∀ b, (g⁻¹ * m) ((F0 X u).e b) = (F0 X u).e b := fun b => by
    show g.symm (m ((F0 X u).e b)) = (F0 X u).e b
    rw [hmE b]
    exact g.symm_apply_apply _
  have hamap : (g⁻¹ * m) • t₂.lam' = t₁.lam' := by
    rw [mul_smul, hmΛ, ← hgl, inv_smul_smul]

  have hrow := (Y.rowsOK u).2 t₁.lam' ((Y.rowsOK u).1 _ t₁.mem')
  have hl : t₂.lam' = t₁.lam' :=
    hrow.unique ⟨t₂.mem', g⁻¹ * m, stab_of_fix u hai hafix, (gmap_eq_smul _ _).trans hamap⟩
      ⟨t₁.mem', 1, stab_of_fix u (one_mem _) (fun _ => rfl), gmap_one' _⟩
  refine ⟨hl.symm, n₀, g⁻¹ * m, nlam_of_inN (X.Fu u) (tu_ne D u) hnN hnΛ, hai, ?_, hafix, m⁻¹, ?_, ?_⟩
  · rw [gmap_eq_smul]
    rw [hl] at hamap
    exact hamap
  · have hmΛ' : m • t₁.lam' = t₁.lam' := by
      rw [← hl]
      exact hmΛ
    exact GlobalTheory.LoopC.FrEqv.symm_mem_NLam (nlam_of_inN (X.Fu u) (tu_ne D u) hmN hmΛ')
  · rw [hg]
    group
end GlobalTheory.TypeAsm.FibProof
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.equivFramesSameSecondLatticeFiber_proof : GlobalTheory.TypeAsm.FibC := by
  first | exact @GlobalTheory.TypeAsm.FibProof.fibC | exact GlobalTheory.TypeAsm.FibProof.fibC | (intros; apply GlobalTheory.TypeAsm.FibProof.fibC <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Obj
variable {D : D7} {X : HidaSetting D}
theorem Ft_e' {Y : Full X} {u : D.what₂.Word} (t : GT Y u) (a : Fin (D.R.rS + 1)) :
    (Ft t).e a = t.lin ((F0 X u).e a) := by
  have hi : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  show (mapLF t.lin (lf D (X.Fu u))).fl.fvec a = t.lin ((lf D (X.Fu u)).fl.fvec a)
  unfold mapLF
  simp only [dif_pos hi]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [FlagG.fvec, Fin.snoc_last, mapFlag]
  · simp only [FlagG.fvec, Fin.snoc_castSucc, mapFlag]
end Obj
end GlobalTheory.TypeAsm.InjProof
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
section Core
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
theorem core (F G₁ G₂ : FlagD H r) (γ n n' a : V ≃ₗ[K] V)
    (hG₁ : ∀ c, G₁.e c = γ (F.e c)) (hG₂ : ∀ c, G₂.e c = n (γ (a (n' (F.e c)))))
    (hn : ∀ x y, H.B (n x) (n y) = H.B x y)
    (hnX : ∀ x ∈ F.X, n x ∈ F.X) (hnP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n x - x ∈ F.X)
    (hnsX : ∀ x ∈ F.X, n.symm x ∈ F.X)
    (hnsP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n.symm x - x ∈ F.X)
    (hn'X : ∀ x ∈ F.X, n' x ∈ F.X) (hn'P : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n' x - x ∈ F.X)
    (hn'sX : ∀ x ∈ F.X, n'.symm x ∈ F.X)
    (ha : ∀ c, a (F.e c) = F.e c)
    (hI : ∀ x ∈ F.X, (∀ v ∈ V0 F G₁, H.B v x = 0) → x ∈ G₁.X)
    {v p y₁ y₂ : V} (hv : ∀ c, H.B (F.e c) v = 0) (hp : ∀ c, H.B (F.e c) p = 0)
    (hy₁ : y₁ ∈ wSp F G₁) (hy₁p : y₁ - p ∈ F.X) (hy₁v : y₁ - γ v ∈ G₁.X)
    (hy₂ : y₂ ∈ wSp F G₂) (hy₂p : y₂ - p ∈ F.X) (hy₂v : y₂ - n (γ (a (n' v))) ∈ G₂.X) :
    a v - v ∈ F.X := by
  set g₂ : V ≃ₗ[K] V := ((n'.trans a).trans γ).trans n with hg₂
  have hg₂a : ∀ x, g₂ x = n (γ (a (n' x))) := fun x => rfl
  have hX₁ : G₁.X = F.X.map (γ : V →ₗ[K] V) := X_map γ hG₁
  have hX₂ : G₂.X = F.X.map (g₂ : V →ₗ[K] V) := X_map g₂ (fun c => by rw [hg₂a]; exact hG₂ c)
  have hafX : ∀ x ∈ F.X, a x = x := fun x hx => fix_X (a : V →ₗ[K] V) ha hx

  have hnγX : ∀ x ∈ F.X, n (γ x) ∈ G₂.X := by
    intro x hx
    rw [hX₂]
    refine Submodule.mem_map.2 ⟨n'.symm x, hn'sX x hx, ?_⟩
    change g₂ (n'.symm x) = n (γ x)
    rw [hg₂a, LinearEquiv.apply_symm_apply, hafX x hx]
  have hzP : ∀ b : Fin r, H.B (F.e b.castSucc) F.z = 0 := fun b => F.zperp b
  have hnV0 : ∀ u ∈ V0 F G₁, n u ∈ V0 F G₂ := by
    intro u hu
    have hle : V0 F G₁ ≤ (V0 F G₂).comap (n : V →ₗ[K] V) := by
      refine sup_le (sup_le ?_ ?_) (Submodule.span_le.2 ?_)
      · intro x hx; exact isotropicSpan_first_le_framePairSpace (hnX x hx)
      · intro x hx
        rw [hX₁] at hx
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
        exact isotropicSpan_second_le_framePairSpace (hnγX y hy)
      · rintro x (rfl | rfl)
        · change n F.z ∈ V0 F G₂
          have : n F.z = F.z + (n F.z - F.z) := by abel
          rw [this]
          exact Submodule.add_mem _ (lastVector_first_mem_framePairSpace F G₂) (isotropicSpan_first_le_framePairSpace (hnP _ hzP))
        · change n (G₁.z) ∈ V0 F G₂
          have hx0 : n' F.z - F.z ∈ F.X := hn'P _ hzP
          have hz2 : G₂.z = n (γ F.z) + n (γ (n' F.z - F.z)) := by
            rw [FlagD.z, hG₂, ← map_add, ← map_add]
            congr 2
            have : n' (F.e (Fin.last r)) = F.z + (n' F.z - F.z) := by rw [FlagD.z]; abel
            rw [this, map_add, hafX _ hx0]
            have : a F.z = F.z := ha (Fin.last r)
            rw [this]
          have h1 : G₁.z = γ F.z := hG₁ (Fin.last r)
          rw [h1]
          have : n (γ F.z) = G₂.z - n (γ (n' F.z - F.z)) := by rw [hz2]; abel
          rw [this]
          exact Submodule.sub_mem _ (lastVector_second_mem_framePairSpace F G₂) (isotropicSpan_second_le_framePairSpace (hnγX _ hx0))
    exact hle hu

  rw [hX₁] at hy₁v
  obtain ⟨x₁, hx₁, hx₁e⟩ := Submodule.mem_map.1 hy₁v
  rw [hX₂] at hy₂v
  obtain ⟨x₂, hx₂, hx₂e⟩ := Submodule.mem_map.1 hy₂v
  have hvP : ∀ b : Fin r, H.B (F.e b.castSucc) v = 0 := fun b => hv _
  have hx'' : n' v - v + n' x₂ ∈ F.X := Submodule.add_mem _ (hn'P v hvP) (hn'X x₂ hx₂)
  have hy₂' : n.symm y₂ = γ (a v + (n' v - v + n' x₂)) := by
    have e1 : y₂ = g₂ (v + x₂) := by
      rw [map_add]; change y₂ = n (γ (a (n' v))) + g₂ x₂
      rw [show g₂ x₂ = (g₂ : V →ₗ[K] V) x₂ from rfl, hx₂e]; abel
    rw [e1, hg₂a, LinearEquiv.symm_apply_apply]
    congr 1
    have e2 : n' (v + x₂) = v + (n' v - v + n' x₂) := by rw [map_add]; abel
    rw [e2, map_add, hafX _ hx'']
  have hy₁' : y₁ = γ (v + x₁) := by
    rw [map_add]; change y₁ = γ v + (γ : V →ₗ[K] V) x₁
    rw [hx₁e]; abel

  set d := y₁ - n.symm y₂ with hd
  have hdX : d ∈ F.X := by
    have e : d = (y₁ - p) - n.symm (y₂ - p) - (n.symm p - p) := by rw [hd, map_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hy₁p (hnsX _ hy₂p)) (hnsP p (fun b => hp _))
  have hdP : ∀ u ∈ V0 F G₁, H.B u d = 0 := by
    intro u hu
    have h1 : H.B u y₁ = 0 := B_sw ((mem_perp_iff H _ _).1 hy₁ u hu)
    have h2 : H.B u (n.symm y₂) = 0 := by
      have := hn u (n.symm y₂)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [← this]
      exact B_sw ((mem_perp_iff H _ _).1 hy₂ _ (hnV0 u hu))
    rw [hd, map_sub, h1, h2, sub_zero]
  have hdG := hI d hdX hdP
  rw [hX₁] at hdG
  obtain ⟨x₃, hx₃, hx₃e⟩ := Submodule.mem_map.1 hdG
  have e3 : γ x₃ = γ (v + x₁ - (a v + (n' v - v + n' x₂))) := by
    change (γ : V →ₗ[K] V) x₃ = _
    rw [hx₃e, hd, hy₂', hy₁', map_sub]
  have e4 := γ.injective e3
  have e5 : a v - v = x₁ - (n' v - v + n' x₂) - x₃ := by rw [e4]; abel
  rw [e5]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hx₁ hx'') hx₃
end Core
end GlobalTheory.TypeAsm.InjProof
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem injC : InjC := by
  intro D large₂ X Y u hStd W HW hEmb t₁ t₂ hN hlam hEqv h hH₁ hH₂
  obtain ⟨N, hd, hS, hS'⟩ := hN
  obtain ⟨hEq', n, a, hnL, ha_isom, ha_gmap, ha_fix, n', hn'L, hlin⟩ := GlobalTheory.T.equivFramesSameSecondLatticeFiber_proof D large₂ X Y u hStd t₁ t₂ hlam hEqv
  have hXF := fixedFrameOfWord_isotropicSpan_eq (X := X) u

  have hI : ∀ x ∈ (F0 X u).X, (∀ v ∈ V0 (F0 X u) (Ft t₁), (HV D).B v x = 0) → x ∈ (Ft t₁).X := by
    intro x hx hperp
    have hfull := (GlobalTheory.DegCnt.NFGeom.full N).2.2.2.2.2.1
    rw [GlobalTheory.DegAsm.AdaptInv.x_eq hS] at hfull
    rw [GlobalTheory.DegAsm.AdaptInv.sitesCommonSpace_v0_eq_Vp hS hS'] at hfull
    have := ((hfull x hx).1 hperp).2
    rwa [GlobalTheory.DegAsm.AdaptInv.x_eq hS'] at this
  have hnX : ∀ x ∈ (F0 X u).X, n x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hnL
  have hnsX : ∀ x ∈ (F0 X u).X, n.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL)
  have hn'X : ∀ x ∈ (F0 X u).X, n' x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hn'L
  have hn'sX : ∀ x ∈ (F0 X u).X, n'.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hn'L)
  have hnP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hnL.2.2 x (orth_of u hx)
  have hnsP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n.symm x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL).2.2 x (orth_of u hx)
  have hn'P : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n' x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hn'L.2.2 x (orth_of u hx)
  have hn : ∀ x y, (HV D).B (n x) (n y) = (HV D).B x y := fun x y => hnL.1.1 y x
  have hG₂ : ∀ c, (Ft t₂).e c = n (t₁.lin (a (n' ((F0 X u).e c)))) := by
    intro c; rw [Ft_e', hlin]; rfl
  have hemb : ∀ w : W, ∀ c, (HV D).B ((F0 X u).e c) (W.subtype w) = 0 :=
    fun w => (hEmb.2 _).2 (Submodule.mem_sup_left ⟨w, rfl⟩)
  have hkey : ∀ w : W, a (w : (VS D).V) - w ∈ (F0 X u).X := by
    intro w
    obtain ⟨y₁, hy₁, hy₁p, hy₁v⟩ := hH₁ w
    obtain ⟨y₂, hy₂, hy₂p, hy₂v⟩ := hH₂ w
    have hy₂v' : y₂ - n (t₁.lin (a (n' (W.subtype w)))) ∈ (Ft t₂).X := by
      rw [hlin] at hy₂v; exact hy₂v
    exact core (F0 X u) (Ft t₁) (Ft t₂) t₁.lin n n' a (Ft_e' t₁) hG₂ hn hnX hnP hnsX hnsP hn'X hn'P hn'sX
      ha_fix hI (hemb w) (hemb (h w)) hy₁ hy₁p hy₁v hy₂ hy₂p hy₂v'

  have hafX : ∀ x ∈ (F0 X u).X, a x = x := fun x hx => fix_X (a : (VS D).V →ₗ[D.host.E] (VS D).V) ha_fix hx
  have haL : a ∈ NLam t₁.lam' (lf D (X.Fu u)) := by
    refine ⟨⟨ha_isom, ha_gmap⟩, fun j x hx => ?_, fun x hx => ?_⟩
    · have hxX : x ∈ (F0 X u).X := by
        rw [hXF]
        refine (Submodule.span_mono ?_) hx
        rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
      rw [hafX x hxX, sub_self]; exact Submodule.zero_mem _
    · have hxP := of_orth u hx
      set F := F0 X u
      have hzz : (HV D).B F.z F.z ≠ 0 := by rw [FlagD.z, F.zz]; exact neg_ne_zero.2 F.hT
      set c := (HV D).B x F.z / (HV D).B F.z F.z
      set x' := x - c • F.z
      have hx'c : ∀ k, (HV D).B (F.e k) x' = 0 := by
        intro k
        refine B_sw ?_
        refine Fin.lastCases ?_ (fun b => ?_) k
        · change (HV D).B x' F.z = 0
          simp only [x', c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp
          ring
        · simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have hz0 : (HV D).B F.z (F.e b.castSucc) = 0 := B_sw (F.zperp b)
          rw [B_sw (hxP b), hz0]
          simp
      obtain ⟨y, hy, x0, hx0, hyx⟩ := Submodule.mem_sup.1 ((hEmb.2 x').1 hx'c)
      obtain ⟨w, rfl⟩ := hy
      have hz : a F.z = F.z := ha_fix (Fin.last _)
      have ex : x = W.subtype w + x0 + c • F.z := by rw [hyx]; simp [x']
      have : a x - x = a (W.subtype w) - W.subtype w := by
        rw [ex, map_add, map_add, map_smul, hz, hafX x0 hx0]; abel
      rw [this, ← hXF]
      exact hkey w
  refine GlobalTheory.TypeAsm.eqC_holds D X Y u t₁ t₂ hlam hEq' ⟨n, hnL, n'.trans a,
    Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_trans hn'L haL, ?_⟩
  rw [hlin]
  ext x; rfl
end GlobalTheory.TypeAsm.InjProof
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

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TypeAsm.InjC := by
  first | exact @GlobalTheory.TypeAsm.InjProof.injC | exact GlobalTheory.TypeAsm.InjProof.injC | (intros; apply GlobalTheory.TypeAsm.InjProof.injC <;> assumption)
