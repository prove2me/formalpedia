-- Prove2me | solution 1 for GlobalTheory.ConjRefChar.exists_chiAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:10.391486+00:00
-- url     : https://prove2.me/submissions/cbb85147-12fe-4be9-a078-3eab39337628

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Definitions.hex_62.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateReferenceCharactersGoodEmbeddings
import Theorems.hex_df.hex_49.Thm_GlobalTheory_ConjRefChar_tauE_injective
import Theorems.hex_c8.hex_d9.Thm_GlobalTheory_ConjRefChar_exists_conj
import Theorems.hex_d2.hex_f9.Thm_GlobalTheory_ConjRefChar_reference_lift_character_exponent_neg_base
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_df.hex_eb.Thm_Formalism_IndefR_FWT_embV_spec
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3d.hex_93.Thm_GlobalTheory_ConjReading_branch_of_pins
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_85.hex_be.Thm_GlobalTheory_GridWeil_triv_base
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_SmoothForms_RealPts_tauE_injective
import Theorems.hex_34.hex_23.Thm_GlobalTheory_StdRat_tauE_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct nonZeroDivisors Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjRefChar
open GlobalTheory.HeckeConj
namespace GlobalTheory.ConjRefChar
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F), T.Q.Pins → AlgTie T → R.toLevCh.Is A.μ0 → ValKs R → ∃ (chiW : ℕ → (T.Q.c.F →+* ℂ) → (AE D)ˣ →* Circle), (∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), GoodEmb T.Q.c (res T σ) → ChiAt R i σ (chiW ((i : ℕ) + 1) (res T σ))) ∧ ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → IsHeckeChar D (chiW j σ) ∧ (∀ a, chiW j σ (idF D a) = 1) ∧ MuConj T.σ₀ σ (chiW j T.σ₀) (chiW j σ) := by
  intro D G _ _ Pl0 T0 A T _ R hp ha hL hv
  classical
  have e0 : res T D.what₂.embLL = T.σ₀ := res_embLL T ha hp.2.2.1
  have e1 : ∀ y : T.Q.c.F, D.what₂.embLL (algebraMap T.Q.c.F D.what₂.LL y) = T.σ₀ y := RingHom.congr_fun e0
  have key : ∀ (j : ℕ) (σ : T.Q.c.F →+* ℂ), ∃ χ : (AE D)ˣ →* Circle, ∀ i : Fin D.R.m, j = (i : ℕ) + 1 →
      (IsHeckeChar D χ ∧ (∀ a, χ (idF D a) = 1) ∧
      (∀ ℓ : D.what₂.Tau → D.what₂.Tau, (∀ ρ, relab T.Q.c σ (tauE D (ℓ ρ)) = tauE D ρ) →
        ∀ ρ, HasInfExp D χ ρ (-(D.hc (ℓ ρ)).e i)) ∧
      ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → ∃ y : T.Q.c.F, ((R.mu0 ((i : ℕ) + 1) x : Circle) : ℂ) = T.σ₀ y ∧
        ((χ x : Circle) : ℂ) = σ y) ∧ (σ = T.σ₀ → χ = R.mu0 ((i : ℕ) + 1)) := by
    intro j σ
    by_cases hj : ∃ i : Fin D.R.m, j = (i : ℕ) + 1
    swap
    · exact ⟨1, fun i hi => absurd ⟨i, hi⟩ hj⟩
    obtain ⟨i, rfl⟩ := hj
    have hH : IsHeckeChar D (R.mu0 ((i : ℕ) + 1)) := (hL.mu0 i).1
    have hF : ∀ a, R.mu0 ((i : ℕ) + 1) (idF D a) = 1 := GlobalTheory.GridWeil.triv_base (hL.mu0 i) (R.C.isMu0 i).triv
    have hy : ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 →
        ∃ y : T.Q.c.F, ((R.mu0 ((i : ℕ) + 1) x : Circle) : ℂ) = T.σ₀ y := fun x hx =>
      (hv i x hx).imp fun y h => h.trans (e1 y)
    by_cases hσ : σ = T.σ₀
    · subst hσ
      refine ⟨R.mu0 ((i : ℕ) + 1), fun i' hi => ?_⟩
      obtain rfl : i = i' := Fin.ext (Nat.succ_injective hi)
      refine ⟨⟨hH, hF, fun ℓ hℓ ρ => ?_, fun x hx => (hy x hx).imp fun y h => ⟨h, h⟩⟩, fun _ => rfl⟩
      rw [show ℓ ρ = ρ from tauE_injective D ((RingHom.ext fun _ => rfl).trans (hℓ ρ))]
      exact reference_lift_character_exponent_neg_base hL i ρ
    · obtain ⟨χ, hχ⟩ := exists_conj D T.Q _ hH hF hy (fun τ => -(D.hc τ).e i) (reference_lift_character_exponent_neg_base hL i) σ
      refine ⟨χ, fun i' hi => ?_⟩
      obtain rfl : i = i' := Fin.ext (Nat.succ_injective hi)
      exact ⟨hχ, fun h => absurd h hσ⟩
  choose χ hχ using key
  refine ⟨χ, fun i σ hσ => ?_, fun j hj σ _ => ?_⟩
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hχ _ (res T σ) i rfl
    refine ⟨h1, h2, h3 (lab σ) fun ρ => ?_, fun x hx => (h4 x hx).imp fun y h => ⟨h.1.trans (e1 y).symm, h.2⟩,
      fun h => h5 (h.trans e0)⟩
    refine Eq.trans (RingHom.ext fun x => ?_) ((GlobalTheory.ConjReading.branch_of_pins T ha hp σ ρ).1 hσ)
    refine congrArg σ (D.what₂.embLL.injective ((e1 _).trans ?_))
    exact (RingHom.congr_fun (embV_spec (RingHom.id _) D.what₂.embLL rfl (lab σ ρ)) x).symm
  · obtain ⟨i, rfl⟩ : ∃ i : Fin D.R.m, j = (i : ℕ) + 1 :=
      ⟨⟨j - 1, by have := hj.1; have := hj.2; omega⟩, by have := hj.1; show j = j - 1 + 1; omega⟩
    obtain ⟨⟨h1, h2, -, h4⟩, -⟩ := hχ _ σ i rfl
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [(hχ _ T.σ₀ i rfl).2 rfl]
    exact h4 x hx.1
end GlobalTheory.ConjRefChar
