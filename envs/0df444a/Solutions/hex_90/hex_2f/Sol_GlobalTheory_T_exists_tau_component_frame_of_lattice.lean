-- Prove2me | solution 1 for GlobalTheory.T.exists_tau_component_frame_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:21:06.285459+00:00
-- url     : https://prove2.me/submissions/4d4652c8-9652-48b1-841e-e080d076537c

import Mathlib
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLatticeStatement
import Theorems.hex_ed.hex_0b.Thm_GlobalTheory_Cyc_CrysDeRham_isDR_of_isCrysOn
import Theorems.hex_91.hex_dd.Thm_GlobalTheory_Cyc_Decomp_exists_decompletion
import Theorems.hex_a9.hex_99.Thm_GlobalTheory_Cyc_exists_ratBasis_of_isMat
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_DeRhamSymbolBasis_exists_symbol_basis
import Theorems.hex_60.hex_75.Thm_GlobalTheory_EigenCoord_exists_matrix
import Theorems.hex_09.hex_d4.Thm_GlobalTheory_EmbeddingJump_proj_eq_zero
import Theorems.hex_ac.hex_c2.Thm_GlobalTheory_TauFrame_Ks_mono
import Theorems.hex_01.hex_49.Thm_GlobalTheory_TauFrame_act_fix
import Theorems.hex_dd.hex_24.Thm_GlobalTheory_TauFrame_conj_mem_subC
import Theorems.hex_c1.hex_b4.Thm_GlobalTheory_TauFrame_exists_sep_elem
import Theorems.hex_2d.hex_11.Thm_GlobalTheory_TauFrame_exists_undo
import Theorems.hex_77.hex_c5.Thm_GlobalTheory_TauFrame_finite_jumps
import Theorems.hex_1b.hex_b9.Thm_GlobalTheory_TauFrame_frame_of_idem
import Theorems.hex_18.hex_6d.Thm_GlobalTheory_TauFrame_mulMat_comm
import Theorems.hex_70.hex_87.Thm_GlobalTheory_TauFrame_mulMat_eq
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_TauFrame_norm_mulVec_le
import Theorems.hex_4c.hex_6f.Thm_GlobalTheory_TauFrame_rat_mem_subC
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_TauFrame_sep_idem
import Theorems.hex_8e.hex_ff.Thm_GlobalTheory_TauFrame_toC_apply
import Theorems.hex_45.hex_a1.Thm_GlobalTheory_ThetaTie_nonempty_thetaL
import Theorems.hex_3e.hex_c1.Thm_GlobalTheory_exists_integral_factor_of_idempotent_subfield
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]
theorem frame_of_dec (P : LocPrime l) (AI : LocAinf l P) (Θ : ThetaL P AI) (K LL : FinExt l)
    (m : ℕ) (hKm : K.1 ≤ Ks K m) (h7K : fontCore (P.PD K))
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (hDR : IsDR (P.PD K) T.ρ) {d : ℕ} (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)) (hM : IsMat K LL T M A)
    (Dm : Matrix (Fin d) (Fin d) (PadicComplex l))
    (U0 : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l)
    (hD : IsDec AI.actC P.χQ K m M Dm U0 g)
    (hA : ∀ a i j, (Dm⁻¹ * A a * Dm) i j ∈ intC (Ks K m)) :
    ∃ (r : ℕ) (Pm : Matrix (Fin r) (Fin d) (PadicComplex l))
      (U : GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)) (g : GQ l) (J : Finset ℤ),
      (∀ u, u ∈ J → IsJumpV (P.PD K) T.ρ τ u) ∧ {u | IsJumpV (P.PD K) T.ρ τ u}.Finite ∧
      Frame P.χQ K m U g ∧ HTBasis AI.actC P.χQ (Gj K m) U (J : Set ℤ) ∧
      (∀ σ ∈ Gj K m, Pm * M σ = U σ * Pm.map (AI.actC σ)) ∧
      ball l r ⊆ Pm.mulVec '' ball l d ∧
      (∀ x ∈ ball l d, (l : PadicComplex l) • Pm.mulVec x ∈ ball l r) ∧
      ∀ y : Fin d → ℚ_[l],
        Pm.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) ∈ Pm.mulVec '' ball l d →
        ∀ a, ‖y a‖ ≤ 1 := by
  haveI := K.2
  have ha : IsActC AI.actC := ⟨AI.actC_ext, AI.actC_norm⟩
  obtain ⟨b, hbM, hbA, hbT⟩ := exists_ratBasis_of_isMat l K LL T d M A hM
  obtain ⟨n, α, β, h1, h2⟩ := exists_sep_elem ℚ_[l] ↥K.1
  have hfin := finite_jumps P K LL h7K T τ b
  obtain ⟨B, hB⟩ : ∃ B : ↥LL.1 →ₐ[ℚ_[l]] Matrix (Fin d) (Fin d) (PadicComplex l),
      B = mulMat (PadicComplex l) b := ⟨_, rfl⟩
  have hBe : ∀ a, B a = Matrix.of fun i k =>
      algebraMap ℚ_[l] (PadicComplex l) (b.repr (a • b k) i) := fun a => by rw [hB, mulMat_eq]
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) (Fin d) (PadicComplex l),
      E = ∑ j, toC K (β j) • B (τ (α j)) := ⟨_, rfl⟩
  have hEE : E * E = E := by
    rw [hE]
    exact sep_idem (B.comp τ) (toC K) α β h1 h2
  have hG : Gj K m ≤ GK K := IntermediateField.fixingSubgroup_le hKm
  have hβ : ∀ x : ↥K.1, toC K x ∈ subC (Ks K m) := fun x => ⟨x, hKm x.2, rfl⟩
  have hEM : ∀ σ ∈ Gj K m, E * M σ = M σ * E := by
    intro σ hσ
    rw [hE, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hB,
      mulMat_comm _ b _ (T.ρ ⟨σ, hG hσ⟩) (M σ) (hbM ⟨σ, hG hσ⟩)]
  have hEσ : ∀ σ ∈ Gj K m, E.map (AI.actC σ) = E := by
    intro σ hσ
    ext i k
    refine act_fix ha hσ ?_
    rw [hE, Matrix.sum_apply]
    refine sum_mem fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, hBe]
    exact mul_mem (hβ _) (rat_mem_subC _ _)
  have hEF : ∀ i k, (Dm⁻¹ * E * Dm) i k ∈ subC (Ks K m) := by
    intro i k
    rw [hE, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    refine mul_mem (hβ _) (conj_mem_subC LL _ B _ _ (fun a i k => ?_) _ _ _)
    have : B a = A a := by
      rw [hBe]
      ext i k
      exact (hbA a i k).symm
    rw [this]
    exact (hA a i k).1
  have hDD : Dm * Dm⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD.1
  obtain ⟨r, R, S, hR, hS, hRS, hRe, heSR⟩ := GlobalTheory.exists_integral_factor_of_idempotent_subfield
    (PadicComplex l) (subC (Ks K m)) d (Dm⁻¹ * E * Dm) hEF (by
      calc Dm⁻¹ * E * Dm * (Dm⁻¹ * E * Dm) = Dm⁻¹ * (E * (Dm * Dm⁻¹) * E) * Dm := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDD, Matrix.mul_one, hEE])
  have ht : IsUnit (P.ιB P.tB) := by
    rw [← P.period_datum_t_eq K]
    exact (P.PD K).t_unit.map _
  obtain ⟨u, y, hy0, hyD, hli, hfix⟩ := GlobalTheory.DeRhamSymbolBasis.exists_symbol_basis l P AI Θ K LL T
    hDR d b M hbM ht.unit ht.unit_spec
  obtain ⟨c1, c2, c3, c4, c5, Q, hQ⟩ := frame_of_idem AI.actC P.χQ ha K m d r M U0 Dm E g hD hEM
    hEσ hEF R S hR hS hRS hRe heSR (fun k i => Θ.θ (y k i)) u hli
    (fun σ hσ k => hfix σ (hG hσ) k) (hfin.toFinset : Set ℤ) (by
      intro k hk
      by_contra hJ
      apply hk
      have := GlobalTheory.EmbeddingJump.proj_eq_zero l P AI Θ K LL T τ d b n α β h1 ht.unit ht.unit_spec
        (u k) (y k) (hy0 k) (hyD k) (by simpa using hJ)
      rw [hE]
      simp only [hBe, toC_apply]
      exact this)
  refine ⟨r, R * Dm⁻¹, _, g, hfin.toFinset, fun u hu => by simpa using hu, hfin, c1, c2, c3, c4, c5,
    ?_⟩
  rintro z ⟨x, hx, hxz⟩
  obtain ⟨ι, hι⟩ := exists_undo K LL τ
  obtain ⟨ρ, Pr, p1, p2, p3⟩ := GlobalTheory.EigenCoord.exists_matrix l K LL T d b hbT ι
  have hPE : Pr * E = Pr := by
    rw [hE, Matrix.mul_sum]
    have : ∀ j, Pr * (toC K (β j) • B (τ (α j))) = toC K (α j * β j) • Pr := by
      intro j
      rw [Matrix.mul_smul, hBe, p2, hι, smul_smul, map_mul, mul_comm, toC_apply K (α j)]
    simp only [this]
    rw [← Finset.sum_smul, ← map_sum, h2, map_one, one_smul]
  apply p3
  have : Pr.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (z a)) = Pr.mulVec x := by
    have h3 : ∀ v, Pr.mulVec v = Pr.mulVec (Q.mulVec ((R * Dm⁻¹).mulVec v)) := fun v => by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, hPE]
    rw [h3 x, h3, hxz]
  rw [this]
  exact norm_mulVec_le _ _ p1 hx
end GlobalTheory.TauFrame
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]
theorem exists_tau_frame : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (τ : S.K →ₐ[S.Qp] S.LL), HypW S E T M0 h0 → ∀ (d : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)), IsMat K LL T M A → ∃ (r : ℕ) (Pm : Matrix (Fin r) (Fin d) (PadicComplex l)) (U : GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)) (g : GQ l) (J : Finset ℤ), (∀ u, u ∈ J → IsJumpV S.PD T.ρ τ u) ∧ {u | IsJumpV S.PD T.ρ τ u}.Finite ∧ Frame (D.loc l).χQ K (mN l s (M0 + h0)) U g ∧ HTBasis (D.locA l).actC (D.loc l).χQ (Gj K (mN l s (M0 + h0))) U (J : Set ℤ) ∧ (∀ σ ∈ Gj K (mN l s (M0 + h0)), Pm * M σ = U σ * Pm.map ((D.locA l).actC σ)) ∧ ball l r ⊆ Pm.mulVec '' ball l d ∧ (∀ x ∈ ball l d, (l : PadicComplex l) • Pm.mulVec x ∈ ball l r) ∧ ∀ y : Fin d → ℚ_[l], Pm.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) ∈ Pm.mulVec '' ball l d → ∀ a, ‖y a‖ ≤ 1 := by
  intro D HW F h7 l _ K s LL h S E T M0 h0 τ hW d M A hM
  obtain ⟨Θ⟩ := GlobalTheory.ThetaTie.nonempty_thetaL D l
  obtain ⟨Dm, U, g, hD, hA⟩ := GlobalTheory.Cyc.Decomp.exists_decompletion D HW F l K s LL h T M0 h0 hW d M A hM
  have hKm : K.1 ≤ Ks K (mN l s (M0 + h0)) :=
    h.2.2.1.trans (Ks_mono K (by unfold mN; omega))
  exact frame_of_dec (D.loc l) (D.locA l) Θ K LL _ hKm (h7 l K) T τ
    (GlobalTheory.Cyc.CrysDeRham.isDR_of_isCrysOn D HW h7 l K s LL h T hW.1) M A hM Dm U g hD hA
end GlobalTheory.TauFrame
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (τ : S.K →ₐ[S.Qp] S.LL), HypW S E T M0 h0 → ∀ (d : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)), IsMat K LL T M A → ∃ (r : ℕ) (Pm : Matrix (Fin r) (Fin d) (PadicComplex l)) (U : GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)) (g : GQ l) (J : Finset ℤ), (∀ u, u ∈ J → IsJumpV S.PD T.ρ τ u) ∧ {u | IsJumpV S.PD T.ρ τ u}.Finite ∧ Frame (D.loc l).χQ K (mN l s (M0 + h0)) U g ∧ HTBasis (D.locA l).actC (D.loc l).χQ (Gj K (mN l s (M0 + h0))) U (J : Set ℤ) ∧ (∀ σ ∈ Gj K (mN l s (M0 + h0)), Pm * M σ = U σ * Pm.map ((D.locA l).actC σ)) ∧ ball l r ⊆ Pm.mulVec '' ball l d ∧ (∀ x ∈ ball l d, (l : PadicComplex l) • Pm.mulVec x ∈ ball l r) ∧ ∀ y : Fin d → ℚ_[l], Pm.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) ∈ Pm.mulVec '' ball l d → ∀ a, ‖y a‖ ≤ 1 := by
  first | exact @GlobalTheory.TauFrame.exists_tau_frame | exact GlobalTheory.TauFrame.exists_tau_frame | (intros; apply GlobalTheory.TauFrame.exists_tau_frame <;> assumption)
