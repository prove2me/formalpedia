-- Prove2me | solution 1 for UpperTheory.V.U3.vlen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:55:02.645484+00:00
-- url     : https://prove2.me/submissions/c3107a8c-e134-4d05-925e-441ee466b4f8

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ad.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ShaInj
import Definitions.hex_f0.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelLower
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_87.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocGood
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenDirected
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_46.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_VlenLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_cc.hex_21.Thm_UpperTheory_V_Kum_lenDirected
import Theorems.hex_e1.hex_5e.Thm_UpperTheory_V_Loc_locGood
import Theorems.hex_32.hex_02.Thm_UpperTheory_V_ML_qoCyc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_c9.hex_fb.Thm_UpperTheory_V_U3_dat_facts
import Theorems.hex_2e.hex_74.Thm_UpperTheory_V_U3_model_lower
import Theorems.hex_9e.hex_08.Thm_UpperTheory_V_U3_sha_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
private theorem first_cohomology_torsion {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (l : ℕ) [Fact l.Prime] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (α : Γ →* Oˣ) (x : H1U (twist₂ l α) (⊤ : Subgroup Γ)) : ∃ a : O, a ≠ 0 ∧ a • x = 0 := by
  classical
  choose k hk0 hk using (UpperTheory.V.ML.qoCyc l O).1
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hc : IsLocallyConstant fun g : Γ => z.1 ⟨g, trivial⟩ :=
    (IsLocallyConstant.iff_continuous _).2 (z.2.1.comp (continuous_id.subtype_mk _))
  have hfin := hc.range_finite
  refine ⟨∏ w ∈ hfin.toFinset, k w, Finset.prod_ne_zero_iff.2 fun w _ => hk0 w, ?_⟩
  have hz : (∏ w ∈ hfin.toFinset, k w) • z = 0 := Subtype.ext (funext fun g =>
    (hk _ _).2 (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨g.1, rfl⟩)))
  rw [← Submodule.Quotient.mk_smul, hz, Submodule.Quotient.mk_zero]
private theorem len_of_torsion (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (M : Type) [AddCommGroup M] [Module O M] (h : ∀ x : M, ∃ a : O, a ≠ 0 ∧ a • x = 0) (n : ℕ∞)
    (hn : ∀ b : O, b ≠ 0 → Module.length O (Submodule.torsionBy O M b) ≤ n) : Module.length O M ≤ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [← Module.length_top]
  refine Kum.lenDirected O _ _ (fun k => Submodule.torsionBy O M (ϖ ^ k)) n ?_ ?_
    fun k => ⟨k, le_rfl, hn _ (pow_ne_zero _ hϖ.ne_zero)⟩
  · intro i j hij
    exact Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow _ hij)
  · intro x _
    obtain ⟨a, ha, hx⟩ := h x
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
    exact Submodule.mem_iSup_of_mem k (Submodule.torsionBy_le_torsionBy_of_dvd _ _ hk.dvd
      ((Submodule.mem_torsionBy_iff _ _).2 hx))
private theorem vs_le {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (m e : ℕ) (θ : G ℚ Ω →* Oˣ) (n : ℕ∞)
    (hn : ∀ b : O, b ≠ 0 → Module.length O (Submodule.torsionBy O (ShaU (Chr.rho l e θ) m ⊤) b) ≤ n) :
    Chr.VS l m e θ ≤ n := by
  refine len_of_torsion O _ (fun x => ?_) _ hn
  obtain ⟨a, ha, hx⟩ := first_cohomology_torsion l O _ x.1
  exact ⟨a, ha, Subtype.ext hx⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.U3
theorem _root_.solution :
    CohInp → LemmaM' → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ (S : D.Ring U g₁), ∀ M : Model S (PadicAlgCl l), Vlen Ω c e ψ ≤ M.len := by
  intro hC hM' Ω _ _ _ K _ _ _ l _ c N _ e ψ D U g₁ hg S M
  haveI : IsLocalRing c.O := c.dvr.toIsLocalRing
  haveI : IsAdicComplete (maximalIdeal c.O) c.O := (UpperTheory.V.Base.dvrFacts l c.O).2.2.2.1
  haveI : Finite (ResidueField c.O) := by
    haveI : IsLocalHom (algebraMap ℤ_[l] c.O) := (UpperTheory.V.Base.dvrFacts l c.O).2.2.1
    haveI : Finite (ResidueField ℤ_[l]) := Finite.of_equiv _ (PadicInt.residueField (p := l)).symm.toEquiv
    exact Module.finite_of_finite (ResidueField ℤ_[l])
  obtain ⟨-, -, -, -, -, hK, h2, -⟩ := dat_facts D
  have hG : LocGood U (D.loc.It U) := Loc.locGood hC.loc D.loc U
  refine vs_le l c.O (l * N) e (Chr.dirG ℚ Ω ψ) _ fun b hb => ?_
  have h := sha_inj D g₁ hg b hb
  refine h.elim fun a h => h.2.elim fun γ hγ => ?_
  exact model_lower S M h2 hg hM' hG D.Ψ_cont hK a h.1 _ γ hγ.1 hγ.2
end UpperTheory.V.U3
