-- Prove2me | solution 1 for GlobalTheory.ClsVal.exists_cusp_isThClsD_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:00:05.505481+00:00
-- url     : https://prove2.me/submissions/ce6d5df9-1c3d-4562-8e70-38295a03e142

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_15.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOfLevelCoverThetaClassSumStatement
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspFormStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsReducedIntegralBasisHarmonicPolynomials
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Theorems.hex_0f.hex_29.Thm_Formalism_L2_PjFree_cusp_ofPj
import Theorems.hex_87.hex_ed.Thm_Formalism_L2_PjFree_holCusp_mem_holSub
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_19.hex_0b.Thm_GlobalTheory_ClassSumUnique_isThClsD_unique
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_ClsVal_exists_cvIs
import Theorems.hex_02.hex_f3.Thm_GlobalTheory_ClsVal_rdU_eq_const_mul_clsSum
import Theorems.hex_db.hex_55.Thm_GlobalTheory_Dict_CuspSum_mem_SS_of_eq_sum_thP
import Theorems.hex_03.hex_39.Thm_GlobalTheory_Dict_DualMark_dual_marking
import Theorems.hex_b3.hex_47.Thm_GlobalTheory_Dict_GenLatCmp_genLat_vset
import Theorems.hex_5f.hex_72.Thm_GlobalTheory_Dict_Lift_anFib_lift
import Theorems.hex_37.hex_39.Thm_GlobalTheory_Dict_ShortRead_halfIntegralGenerator_add_conj_eq_one
import Theorems.hex_ee.hex_fa.Thm_GlobalTheory_Dict_ShortRead_sb_gphi
import Theorems.hex_32.hex_7d.Thm_GlobalTheory_Dict_ShortRead_sb_smul
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_Dict_exists_unitFr_rmul
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Dict_uw_anFib
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_5d.hex_f1.Thm_GlobalTheory_HarmBasis_mem_HHa_of_mem_span
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_72.hex_fc.Thm_GlobalTheory_T_exists_section_of_levelCover_thetaClassSum
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_e4.hex_da.Thm_P2M_GlobalTheory_Dict_ShortRead_theta_smul__57d6050f0e9b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
namespace GlobalTheory.ClsVal
theorem isThClsD_mem_cusp : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), 1 ≤ r → (∀ σ, GoodEmb c σ → Formalism.L2.PjFree.IsUnf (U σ)) → l.A = 1 → d.IsLev → d.l₂.A = 1 → (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) → UnitC d → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (xs : Cl → Vs) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → LastPos Dw a → LatsOK d.l₂.M La Nc → (∀ j, io (xs j) ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ f ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f → f ∈ Formalism.L2.PjFree.cusp Xo c U a n := by
  intro hci E _ _ _ H Dw l Xo c n d r U hr1 hU hA hlev hA₂ hnab hunit Cl _ w La Nc gam vol ep Vs _ _ io xs a hD hL
    hLat hP f hsec hcls
  refine (Formalism.L2.PjFree.mem_cusp Xo c U a n f).2
    ⟨hsec, fun σ hσ => Formalism.L2.PjFree.holCusp_mem_holSub _ _ fun k => ?_⟩
  have hu := hU σ hσ
  obtain ⟨W⟩ := nonempty_uw hu
  letI : Algebra c.F ℂ := σ.toAlgebra
  letI A₂ : Algebra d.c₂.F ℂ := (σ.comp (d.eF.symm : d.c₂.F →+* c.F)).toAlgebra
  have halg : ∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = algebraMap c.F ℂ t := fun t => by
    change σ (d.eF.symm (d.eF t)) = σ t
    rw [AlgEquiv.symm_apply_apply]
  have hσ₂ : GoodEmb d.c₂ (algebraMap d.c₂.F ℂ) := by
    have h1 : d.eF (IntermediateField.inclusion c.le (baseKA l).ρ) =
        IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ := Subtype.ext rfl
    change algebraMap d.c₂.F ℂ (IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ) = _
    rw [← h1, halg]
    exact hσ
  have hn : Even n := hD.2
  have hsd := (uw_lattice E H Dw l Xo c σ r (U σ) hσ hu hr1 W k).2.1
  obtain ⟨Dc, hDe, hk⟩ := exists_dic E H Dw l c σ r W.g n ((U σ).X k) a W.e hσ hu.1 (hu.2.1 k).1
    (hu.2.1 k).2 hsd hD
  have hw : IsIntegral ℤ (H.w0 : E) := H.w0.isIntegral_coe
  have hw' := ShortRead.halfIntegralGenerator_add_conj_eq_one H
  have hM : 0 < d.l₂.M := lt_of_lt_of_le (by norm_num) d.l₂.three_le
  have hN : ∀ j, 0 < Nc j := fun j => (hLat j).2.2.1.pos
  have hΛ : ∀ j, (La j).La ∈ Vset E n d.l₂.M := fun j =>
    (GenLatCmp.genLat_vset E n (La j).La).2.1 _ (Nc j) hM (hLat j).1 (hLat j).2.1 (hLat j).2.2
  obtain ⟨v, hv⟩ :=
    (TensVac.vacua E r _ _ Dc.bas Dc.idx n Dc.sympl hn _ hw hw' _ hsd 1 _ (Base.stdL_mem_Vset n 1)).1

  obtain ⟨x₁, hx₁⟩ := (GlobalTheory.frames_isConnected E r ((U σ).X k)).nonempty
  obtain ⟨b, -, hx, hux⟩ := exists_unitFr_rmul ((U σ).X k) hx₁
  obtain ⟨A, hAm, -⟩ := uw_anFib E H Dw l Xo c σ r (U σ) hσ hu hr1 W k Dc.bas Dc.idx Dc.sympl
    (hDe ▸ Dc.per_eq) (hDe ▸ Dc.ty_eq) ⟨_, hx⟩ hux
  obtain ⟨y₂, hy₂⟩ := hlev.2.2.2.2.2.2.1 ℂ halg (unC (U σ) k ⟨_, hx⟩)
  obtain ⟨A₂', -, mk₂, hmk₂, hA₂', hover⟩ := Lift.anFib_lift E H Dw l Xo c n d halg hlev r _ _ Dc.bas Dc.idx W.e _ _
    _ A Dc.sympl hx hsd y₂ hy₂ _ hAm
  choose Y hY using fun j => (DualMark.dual_marking E H Dw d.l₂ r _ _ mk₂ _ hsd hmk₂
    (Complex.isPrimitiveRoot_exp _ hM.ne')).2.2.2.2 n (Nc j) (hN j)
  obtain ⟨cv, hcv, hcvI⟩ := GlobalTheory.ClsVal.exists_cvIs E H Dw l Xo c n d hσ₂ hA₂ hlev.2.2.2.2.2.2.2.1 hunit r W.g ((U σ).X k)
    Dc.bas Dc.idx W.e _ hr1 Dc.sympl hsd
  obtain ⟨C, -, -, hC⟩ := GlobalTheory.ClsVal.rdU_eq_const_mul_clsSum hci E H Dw l Xo c σ r (U σ) hσ hu hr1 hA W k n a hD Dc hDe v hv
  have hrd := hC d halg hlev hA₂ hnab cv hcv hcvI mk₂ hmk₂ hover
    (fun _ => Or.inr ⟨⟨_, hx⟩, y₂, A₂', hy₂, hA₂'⟩) Cl w La Nc gam vol ep Vs io xs hLat hP Y hY f hsec hcls
  have hG := fun j => ShortRead.sb_gphi Dc.idx Dc.sympl hn hw hw' hsd (hΛ j) hv.1 (fun q => σ (w j q)) (Y j)
  have hwt : Formalism.L2.PjFree.laU (U σ) a n k = wtOf ((U σ).X k) Dc.hr Dc.k Dc.k' n := Dc.wt_eq.symm
  have hs := hu.2.2.2.2.1 a n hD f hsec k
  rw [hwt] at hs ⊢
  refine CuspSum.mem_SS_of_eq_sum_thP E r ((U σ).X k) W.g Dw.p Dc.hr Dc.bas Dc.idx n Dc.sympl hn Dc.k Dc.k' ?_ Cl
    _ _ (fun j => ShortRead.sb_smul (C * cv mk₂ * σ (vol * ((gam j : c.F))⁻¹ * ep j *
      ((((La j).mIdx (Nc j) r : c.F))⁻¹ * ((Nat.card (Fin n → LevQ Dw d.l₂) : c.F))⁻¹ *
        ((La j).zCard (Nc j) r : c.F)))) (hG j))
    (fun j => Dc.mem _ (hP j)) _ (fun x hx => ?_) hs.2.2
  · rcases Nat.eq_zero_or_pos Dw.p with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (hk hL h0)
  · rw [hrd x hx, clsSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ShortRead.theta_smul₂ Dc.hr Dc.idx Dc.sympl hn (hG j) (Dc.mem _ (hP j)) hx, mul_assoc (C * cv mk₂)]
end GlobalTheory.ClsVal
end
section
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaClassSum_dominant_weight_isCuspForm : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), 1 ≤ r → (∀ σ, GoodEmb c σ → Formalism.L2.PjFree.IsUnf (U σ)) → l.A = 1 → d.IsLev → d.l₂.A = 1 → (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) → UnitC d → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (xs : Cl → Vs) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → LastPos Dw a → LatsOK d.l₂.M La Nc → (∀ j, io (xs j) ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ f ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f → f ∈ Formalism.L2.PjFree.cusp Xo c U a n := by
  first | exact @GlobalTheory.ClsVal.isThClsD_mem_cusp | exact GlobalTheory.ClsVal.isThClsD_mem_cusp | (intros; apply GlobalTheory.ClsVal.isThClsD_mem_cusp <;> assumption)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ClsVal
open GlobalTheory GlobalTheory.ClsVal
theorem solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.Pj.Unf Xo c σ r), 1 ≤ r → (∀ σ, GoodEmb c σ → Formalism.L2.Pj.IsUnf (U σ)) → l.A = 1 → CovPin Xo c (fun _ : Unit => d) → GlobalTheory.Dict.UnitC d → ∀ (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ), d.PsiTie ψ → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (bad : ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → LastPos Dw a → (∀ j, DatEq d ψ (w j)) → RepsOK (l := d.l₂) bad La Nc gam → LinearMap.range io ≤ Submodule.span c.F (HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ xs : Cl → Vs, ∃ f ∈ Formalism.L2.Pj.cusp Xo c U a n, IsThClsD Xo c d w La Nc gam vol ep io xs f ∧ ∀ f' ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f' → f' = f := by
  intro hci E _ _ _ H Dw l Xo c n d r U hr hU hA hcov hunit ψ hψ Cl _ w La Nc gam bad vol ep Vs _ _ io a hD hL hw hreps
    hio xs
  obtain ⟨hlev, hA₂, hnab⟩ := hcov ()
  have hLat : LatsOK d.l₂.M La Nc := fun k => ⟨(hreps k).1, (hreps k).2.2.1, (hreps k).2.2.2.1⟩
  have hP : ∀ v, io v ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) := fun v =>
    GlobalTheory.HarmBasis.mem_HHa_of_mem_span subset_rfl (hio (LinearMap.mem_range_self io v))
  obtain ⟨f, hf, hcls⟩ := GlobalTheory.T.exists_section_of_levelCover_thetaClassSum hci E H Dw l Xo c n d hlev (hA₂.trans hA.symm) hnab ψ hψ Cl w La Nc gam vol ep
    Vs io xs a hw hLat fun j => hP _
  refine ⟨f, ?_, hcls, fun f' hf' hcls' => ?_⟩
  · rw [← Formalism.L2.PjFree.cusp_ofPj]
    exact GlobalTheory.T.thetaClassSum_dominant_weight_isCuspForm hci E H Dw l Xo c n d r (fun σ => Formalism.L2.PjFree.Unf.ofPj (U σ)) hr
      (fun σ hσ => (Formalism.L2.PjFree.isUnf_ofPj (U σ)).2 (hU σ hσ)) hA hlev hA₂ hnab hunit Cl w La Nc gam vol ep Vs io xs a
      hD hL hLat (fun j => hP _) f hf hcls
  · exact GlobalTheory.ClassSumUnique.isThClsD_unique hci E H Dw l Xo c n d Cl w La Nc gam vol ep Vs io hlev hnab hLat a hP xs a n
      f' hf' f hf hcls' hcls
