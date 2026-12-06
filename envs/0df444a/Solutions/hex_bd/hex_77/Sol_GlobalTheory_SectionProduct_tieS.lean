-- Prove2me | solution 1 for GlobalTheory.SectionProduct.tieS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:25:10.042895+00:00
-- url     : https://prove2.me/submissions/0f476278-75f8-4a98-a065-740e65037ffd

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
import Theorems.hex_21.hex_54.Thm_Formalism_L2_Pj_CompFin_finite_comp
import Theorems.hex_93.hex_39.Thm_Formalism_L2_Pj_CurveModel_isGen
import Theorems.hex_ef.hex_50.Thm_Formalism_L2_Pj_LocalUnitReduction_mem_of_forall_sup_ker
import Theorems.hex_0b.hex_3f.Thm_Formalism_L2_Pj_LocalUnitReduction_mem_sup_ker
import Theorems.hex_94.hex_d7.Thm_Formalism_L2_Pj_curveInj
import Theorems.hex_c7.hex_33.Thm_Formalism_L2_Pj_hone_of
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff
import Theorems.hex_02.hex_ab.Thm_GlobalTheory_Reg_compSplit_record
import Theorems.hex_1d.hex_71.Thm_GlobalTheory_Reg_genValInj_record
import Theorems.hex_fe.hex_4d.Thm_GlobalTheory_SectionProduct_exists_forall_sub_mem
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_SectionProduct_fractionToIntegralSection_smul_eq
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_SectionProduct_ratio_eq
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_birational_of_formRatios_full_trdeg
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_T_countQAtSt_generic_section_primes
import Theorems.hex_f1.hex_3b.Thm_GlobalTheory_T_curveModel_exists_all_primes_allPoints
import Theorems.hex_1f.hex_f1.Thm_GlobalTheory_curveLoc_of_countQAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
end
end Formalism.MainNotions.Gaps.EtaleWeightGaps
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
namespace GlobalTheory.SectionProduct
section Abstract
variable {K Fr : Type} [Field K] [CommRing Fr] [Algebra K Fr] (J : Ideal Fr)
  {ι : Type} {R : ι → Type} [∀ c, CommRing (R c)] [∀ c, Algebra K (R c)] (φ : ∀ c, Fr →ₐ[K] R c)
theorem exists_equiv_pi [Finite ι] (hinj : ∀ f : Fr, (∀ c, φ c f = 0) → f = 0)
    (hone : ∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → ∀ c c', RingHom.ker (φ c) ≤ Q → RingHom.ker (φ c') ≤ Q → c = c')
    (hloc : ∀ c (r : R c), ∃ a p : Fr,
      (∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → RingHom.ker (φ c) ≤ Q → p ∉ Q) ∧ φ c p * r = φ c a)
    {M : Type} [AddCommGroup M] [Module Fr M] [Module K M] [IsScalarTower K Fr M] (e0 : M)
    (hs : ∀ m : M, ∃ b : Fr, b • e0 = m) (hk : ∀ b : Fr, b • e0 = 0 ↔ b ∈ J)
    {n : ℕ} (t : Fin n → M) (hli : LinearIndependent K t) (hsp : Submodule.span K (Set.range t) = ⊤) :
    letI : ∀ c, Module K (R c ⧸ Ideal.map (φ c) J) := fun c =>
      ((Ideal.Quotient.mk (Ideal.map (φ c) J)).comp (algebraMap K (R c))).toModule
    (∃ e : M ≃ₗ[K] (∀ c, R c ⧸ Ideal.map (φ c) J),
      ∀ (b : Fr) (c : ι), e (b • e0) c = Ideal.Quotient.mk (Ideal.map (φ c) J) (φ c b)) ∧
    n = ∑ᶠ c, Module.finrank K (R c ⧸ Ideal.map (φ c) J) := by
  letI inst : ∀ c, Module K (R c ⧸ Ideal.map (φ c) J) := fun c =>
    ((Ideal.Quotient.mk (Ideal.map (φ c) J)).comp (algebraMap K (R c))).toModule
  letI : Fintype ι := Fintype.ofFinite ι
  let f : Fr →ₗ[K] M := (LinearMap.toSpanSingleton Fr M e0).restrictScalars K
  let g : Fr →ₗ[K] (∀ c, R c ⧸ Ideal.map (φ c) J) :=
    { toFun := fun b c => Ideal.Quotient.mk (Ideal.map (φ c) J) (φ c b)
      map_add' := fun a b => funext fun c => by simp
      map_smul' := fun k b => funext fun c => by
        show Ideal.Quotient.mk _ (φ c (k • b)) =
          Ideal.Quotient.mk _ (algebraMap K (R c) k) * Ideal.Quotient.mk _ (φ c b)
        rw [map_smul, Algebra.smul_def, map_mul] }
  have hf : Function.Surjective f := hs
  have hg : Function.Surjective g := by
    intro x
    choose r hr using fun c => Ideal.Quotient.mk_surjective (x c)
    obtain ⟨b, hb⟩ := exists_forall_sub_mem J φ hone hloc r
    exact ⟨b, funext fun c => (Ideal.Quotient.eq.2 (hb c)).trans (hr c)⟩
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext b
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine (hk b).trans ⟨fun hb => funext fun c => ?_, fun hb => ?_⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)
    · exact LocalUnitReduction.mem_of_forall_sup_ker J φ hinj hone fun c =>
        LocalUnitReduction.mem_sup_ker J φ (hloc c) (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hb c))
  let e : M ≃ₗ[K] (∀ c, R c ⧸ Ideal.map (φ c) J) :=
    (f.quotKerEquivOfSurjective hf).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ g.quotKerEquivOfSurjective hg
  have he : ∀ b, e (f b) = g b := by
    intro b
    have h1 : (f.quotKerEquivOfSurjective hf).symm (f b) = Submodule.Quotient.mk b := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show g.quotKerEquivOfSurjective hg (Submodule.quotEquivOfEq _ _ hker
      ((f.quotKerEquivOfSurjective hf).symm (f b))) = _
    rw [h1]; rfl
  refine ⟨⟨e, fun b c => congrFun (he b) c⟩, ?_⟩
  let bs : Module.Basis (Fin n) K M := Module.Basis.mk hli hsp.ge
  haveI : Module.Finite K M := Module.Finite.of_basis bs
  haveI : Module.Finite K (∀ c, R c ⧸ Ideal.map (φ c) J) := Module.Finite.equiv e
  haveI : ∀ c, Module.Finite K (R c ⧸ Ideal.map (φ c) J) := fun c =>
    Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun c => R c ⧸ Ideal.map (φ c) J) c)
      (Function.surjective_eval c)
  rw [finsum_eq_sum_of_fintype, ← Module.finrank_pi_fintype, ← e.finrank_eq, Module.finrank_eq_card_basis bs,
    Fintype.card_fin]
end Abstract
end GlobalTheory.SectionProduct
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
namespace GlobalTheory.SectionProduct
section Record
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
set_option synthInstance.maxHeartbeats 400000
theorem tie_of {ι : Type} [Finite ι] (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
    (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z) (g0 : B.Cusp j wF)
    (hinj : ∀ f : ↥(Frac0 X la G.w), (∀ Z, phiZ X la G.N (Ω Z) (gF Z) G.w f = 0) → f = 0)
    (hone : ∀ Q : Ideal ↥(Frac0 X la G.w), Q.IsPrime → Jid X la G.w ≤ Q → ∀ Z Z',
      RingHom.ker (phiZ X la G.N (Ω Z) (gF Z) G.w) ≤ Q → RingHom.ker (phiZ X la G.N (Ω Z') (gF Z') G.w) ≤ Q → Z = Z')
    (hloc : ∀ Z (r : RZs X la G.N (Ω Z) (gF Z) G.w), ∃ a p : ↥(Frac0 X la G.w),
      (∀ Q : Ideal ↥(Frac0 X la G.w), Q.IsPrime → Jid X la G.w ≤ Q →
        RingHom.ker (phiZ X la G.N (Ω Z) (gF Z) G.w) ≤ Q → p ∉ Q) ∧
      phiZ X la G.N (Ω Z) (gF Z) G.w p * r = phiZ X la G.N (Ω Z) (gF Z) G.w a)
    (hgen : IsGen (OsK X la G.w) (resF G la g0)) (hB : InBasis G la) :
    letI : ∀ Z, Module (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)) := fun Z =>
      ((Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))).comp
        (algebraMap (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w))).toModule
    (∃ e : SectionSheafQuotient X la G.w wF ≃ₗ[Kp X la G.N] (∀ Z, RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)),
      ∀ (F : B.Cusp j wF) (Z : ι),
        e (resF G la F) Z * Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))
          (lwZ X la G.N (Ω Z) (gF Z) G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF g0)))) =
        Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))
          (lwZ X la G.N (Ω Z) (gF Z) G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF F))))) ∧
    G.del = ∑ᶠ Z, Module.finrank (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)) := by
  have hs : ∀ m : SectionSheafQuotient X la G.w wF, ∃ b : ↥(Frac0 X la G.w), b • resF G la g0 = m := by
    intro m
    obtain ⟨u, hu⟩ := hgen.2 m
    obtain ⟨b, rfl⟩ := toOsK_surjective X la G.w u
    exact ⟨b, (fractionToIntegralSection_smul_eq X G la b _).symm.trans hu⟩
  have hk : ∀ b : ↥(Frac0 X la G.w), b • resF G la g0 = 0 ↔ b ∈ Jid X la G.w := by
    intro b
    rw [← fractionToIntegralSection_smul_eq, ← toOsK_eq_zero_iff]
    refine ⟨fun hb => hgen.1 (hb.trans (zero_smul _ _).symm), fun hb => by rw [hb, zero_smul]⟩
  obtain ⟨⟨e, he⟩, hn⟩ := exists_equiv_pi (Jid X la G.w) (fun Z => phiZ X la G.N (Ω Z) (gF Z) G.w) hinj hone hloc
    (resF G la g0) hs hk (tL G la) hB.1 hB.2
  refine ⟨⟨e, fun F Z => ?_⟩, hn⟩
  obtain ⟨b, hb⟩ := hs (resF G la F)
  have h1 := he b Z
  rw [hb] at h1
  exact (congrArg (· * _) h1).trans (ratio_eq X G la (Ω Z) (gF Z) g0 F b hb)
end Record
end GlobalTheory.SectionProduct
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
open GlobalTheory GlobalTheory.SectionProduct
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)), CurveHyp h j hj hG ka wL wF G S g0 → InBasis G la → TieSSt h j hj hG hT G la g0 := by
  intro D T h j hj hG ka wL wF G hT S g0 la hH hB
  haveI : Finite (Comp (T.Q.Xo j) T.Q.c) := CompFin.finite_comp _ _
  have hV := GlobalTheory.Reg.genValInj_record D T h j hj hG
  have hC := GlobalTheory.Reg.compSplit_record D T h j hj hG
  obtain ⟨M⟩ := GlobalTheory.T.curveModel_exists_all_primes_allPoints D T h j hj hG hT hV hC
    (fun ka wL wF G => (GlobalTheory.T.birational_of_formRatios_full_trdeg D T h j hj hG ka wL wF G).2) hG ka wL wF G la S g0 hH.1 hH.2.1 hH.2.2.1 hH.2.2.2
  exact tie_of (recPlus h j hj) G la (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z) (fun Z => formsEvR j hG hT Z) g0
    (curveInj h j hj hG hT hV G la) (hone_of h j hj hG hT hC ka wL wF G S g0 la hH)
    (GlobalTheory.curveLoc_of_countQAt D T h j hj hG hT (GlobalTheory.T.countQAtSt_generic_section_primes D T h j hj hG hT) ka wL wF G S g0 la hH) M.isGen hB
