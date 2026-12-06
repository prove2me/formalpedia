-- Prove2me | solution 1 for GlobalTheory.KerT.RatLaw.ratStep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:14:03.081609+00:00
-- url     : https://prove2.me/submissions/9f69fcd0-f325-46cd-a558-acfb90bbf0c5

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubstStatement
import Definitions.hex_04.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOneStatement
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValuesStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Theorems.hex_69.hex_32.Thm_Formalism_L2_Ker_divLat_gmap_iff
import Theorems.hex_aa.hex_71.Thm_Formalism_L2_Ker_homAt_gmap_iff
import Theorems.hex_09.hex_78.Thm_Formalism_L2_Ker_indSmooth_of
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_Ker_modulus_pos
import Theorems.hex_34.hex_44.Thm_GlobalTheory_GO_ChSrc_jetInVV_trueWt
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_GO_ChSrc_nuEnd_eq
import Theorems.hex_34.hex_29.Thm_GlobalTheory_GO_ChSrc_trueWt_eq
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_d4.hex_98.Thm_GlobalTheory_KerT_RatLaw_even_rank
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_KerT_RatLaw_jetOp_pull
import Theorems.hex_1c.hex_7c.Thm_GlobalTheory_KerT_RatLaw_muProdLaw
import Theorems.hex_1b.hex_24.Thm_GlobalTheory_KerT_RatLaw_weights
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_Mem_Col2_ChiFacLaw_chiLaw_ambOf
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_Mem_Col2_IndEq_Wx_pull
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_Mem_Col2_IndEq_apply_mem_gmap
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_Mem_Col2_IndEq_conjH_apply
import Theorems.hex_f7.hex_6f.Thm_GlobalTheory_Mem_Col2_IndEq_gmap_toAddSubgroup
import Theorems.hex_da.hex_96.Thm_GlobalTheory_Mem_Col2_IndEq_index_per_ne_zero
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_Mem_Col2_IndEq_perO_gmap
import Theorems.hex_25.hex_4c.Thm_GlobalTheory_Mem_Col2_IndEq_thInd_index
import Theorems.hex_f6.hex_31.Thm_GlobalTheory_Mem_Col2_IndEq_twO_gmap
import Theorems.hex_03.hex_39.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vacEq_ambOf
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_MomT_ThShape_reps_map
import Theorems.hex_f6.hex_bc.Thm_GlobalTheory_MomT_exists_lift_halfAO
import Theorems.hex_0a.hex_8f.Thm_GlobalTheory_PeriodIdealUnit_locP_AA_eq_one
import Theorems.hex_54.hex_8c.Thm_GlobalTheory_RepsMod_exists_reps
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_T_normalisedFamily_latticeHyp_and_smooth
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes
import Theorems.hex_f6.hex_4f.Thm_GlobalTheory_ThetaMove_SeamMoves_aa_ne_bot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
namespace GlobalTheory.Mem.Col2.IndEq
theorem thIndEq_of_vacEq : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (M : ℕ),
    X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → 0 < M → VacEq A a b → A.ThIndEq a b S M := by
  intro X A a b S M hX hL hAA hM hV γ γ' N N' c x ⟨hN, hN', hc, _, hx⟩ z
  have hgN : IsSdLat (gmap γ.1 N) := ⟨gmap_lattice _ _ hN.1, by rw [IsUnimodular, dual_gmap _ γ.2, hN.2]⟩
  have hgN' : IsSdLat (gmap γ'.1 N') := ⟨gmap_lattice _ _ hN'.1, by rw [IsUnimodular, dual_gmap _ γ'.2, hN'.2]⟩
  obtain ⟨t, ht, htx⟩ := exists_lift_halfAO X A a b S N N' M c hL.2.2.2.2.1 hAA hL.2.2.1 hL.2.2.2.1 hN hN' hM hc x hx
  obtain ⟨R, hR⟩ := GlobalTheory.RepsMod.exists_reps _ _ (index_per_ne_zero A hL hN hN' hc)
  have hinj : Function.Injective (conjH γ.1 γ'.1).toLinearMap.toAddMonoidHom := (conjH γ.1 γ'.1).injective
  have hP : per A (gmap γ.1 N) (gmap γ'.1 N') = gmap (conjH γ.1 γ'.1) (per A N N') := perO_gmap _ _ _ _ _
  have hA : ∀ k, halfAO S (per A (gmap γ.1 N) (gmap γ'.1 N')) k = gmap (conjH γ.1 γ'.1) (halfAO S (per A N N') k) :=
    fun k => by rw [hP, halfAO, twO_gmap]; rfl
  have hB : halfBO S (per A (gmap γ.1 N) (gmap γ'.1 N')) c = gmap (conjH γ.1 γ'.1) (halfBO S (per A N N') c) := by
    rw [hP, halfBO, twO_gmap]; rfl
  have h1 := thInd_index X A a b S N N' M c hX hL hAA hN hN' hM hc x hx t ht htx R hR
  have h2 := thInd_index X A a b S _ _ M c hX hL hAA hgN hgN' hM hc (conjH γ.1 γ'.1 x)
    ((divLat_gmap_iff S M γ.1 γ'.1 N N' x).2 hx) (conjH γ.1 γ'.1 t) (by rw [hA, apply_mem_gmap]; exact ht)
    (by
      obtain ⟨h, hh, e⟩ := htx
      refine ⟨conjH γ.1 γ'.1 h, (homAt_gmap_iff S γ.1 γ'.1 N N' h).2 hh, ?_⟩
      rw [← map_sub, ← e]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, map_nsmul])
    (R.map ⟨_, hinj⟩) (by rw [hB, hP]; exact reps_map _ hinj hR)
  rw [← conjH_apply, h1, h2, hA, hB, hP]
  simp only [gmap_toAddSubgroup]
  rw [← AddSubgroup.map_inf _ _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj, ← map_neg, ← Wx_pull A hX γ γ']
  congr 2
  funext v
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Wx_pull A hX γ γ', funext (hV γ γ' N N' hN hN')]
  rfl
end GlobalTheory.Mem.Col2.IndEq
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.RatLaw
theorem solution : ∀ (Z : Dat) (H : D7) (s : Seam H Z.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (B : Base H cc δ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ) (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S) (cst : LocCst Z.X (rowSG Z.Pr sel mu)) (u : Z.Pr.Word) (i : ℕ), i < Z.R.m → Hyp Z s cc δ χ cD sel S mu cst u → B.EqP χ → B.VecP χ → MuqTie Z.Ch sel mu cst → (∀ N N' c x, InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c N N' x → ∀ m : DVar Z.X.Tau (Z.R.N i) (Z.R.N (i + 1)) →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu (Z.W.lamTrue u i) (nuLast Z.W u i) τ) → ∃ k : Z.X.K, (ambOf s B χ cD).σ₀ k = ((ambOf s B χ cD).chiF _ _ N N')⁻¹ * jetC (ambOf s B χ cD).cD ((ambOf s B χ cD).thInd (Sall sel mu u) N N' c x) m) → RatStep Z.W Z.Ch sel mu cst (ambOf s B χ cD) u i (i + 1) := by
  intro Z H s cc δ B χ cD sel S mu cst u i hi h hE hv _ hJ γ γ' N fr N' fr' c x hR
  obtain ⟨hs, hσ, hcc, hδ, hχ, -⟩ := h.ana
  obtain ⟨m0, eta, ht, hc⟩ := h.tied
  have hX := h.ok.fields
  have hPr := h.ok.primes
  have ea := even_rank Z.R i
  have eb := even_rank Z.R (i + 1)
  obtain ⟨hL, hsm⟩ := GlobalTheory.T.normalisedFamily_latticeHyp_and_smooth H Z.X s cc δ B χ cD _ _ hX hs hcc hδ hv ea eb
  have bad := GlobalTheory.ThetaMove.BadPrimes.bad_primes Z.X Z.Pr sel S mu u hX hPr h.isSel h.T_mem h.g_mem
  have hL' : (ambOf s B χ cD).LaHyp (Z.R.N i) (Z.R.N (i + 1)) (Sall sel mu u) :=
    ⟨hL.1, hL.2.1, fun P hP => (bad P hP).1, fun P hP =>
      GlobalTheory.PeriodIdealUnit.locP_AA_eq_one Z.X H s cc δ B χ cD P (bad P hP).2.1 (bad P hP).2.2.1 (h.cop P hP), hL.2.2.2.2⟩
  have hth := GlobalTheory.Mem.Col2.IndEq.thIndEq_of_vacEq Z.X _ _ _ _ _ hX hL' (GlobalTheory.ThetaMove.SeamMoves.aa_ne_bot s B χ cD hcc.1)
    (modulus_pos sel mu cst u (hPr.T_prime u).pos)
    (GlobalTheory.Mem.Col2.JetEx.VacEqPf.vacEq_ambOf H Z.X s cc δ B χ cD _ _ hs hE ea eb) γ γ' N N' c x hR
  have hchi := GlobalTheory.Mem.Col2.ChiFacLaw.chiLaw_ambOf H Z.X s cc δ B χ cD (Z.R.N i) (Z.R.N (i + 1)) hs hχ γ γ' N N' hR.1 hR.2.1
  have hG := indSmooth_of _ _ _ _ _ hsm N N' c x hR
  set A := ambOf s B χ cD with hA
  have hgN : IsSdLat (gmap γ.1 N) := ⟨gmap_lattice _ _ hR.1.1, by rw [IsUnimodular, dual_gmap _ γ.2, hR.1.2]⟩
  have hgN' : IsSdLat (gmap γ'.1 N') := ⟨gmap_lattice _ _ hR.2.1.1, by rw [IsUnimodular, dual_gmap _ γ'.2, hR.2.1.2]⟩
  have hR' : InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c (gmap γ.1 N) (gmap γ'.1 N')
      (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) :=
    ⟨hgN, hgN', hR.2.2.1, hR.2.2.2.1, (divLat_gmap_iff _ _ _ _ _ _ _).2 hR.2.2.2.2⟩
  choose ez hez using fun τ => (Z.W.hc u τ).e_int ⟨i, hi⟩
  have hez' : ∀ τ, (Z.W.row τ).e ⟨i, hi⟩ = ez τ := fun τ => by rw [← h.ok.wts.hc_row u τ]; exact hez τ
  have hmu := fun n => muProdLaw h.ok.fieldsConditions hPr h.isSel u h.T_mem h.g_mem ht hc ⟨i, hi⟩ ez hez' n
  have hV : JetInVV Z.X.K (Z.W.lamTrue u i) (Z.W.lamTrue u (i + 1)) (nuLast Z.W u i) := by
    have := GlobalTheory.GO.ChSrc.jetInVV_trueWt (Z.W.hc u) hi
    rwa [GlobalTheory.GO.ChSrc.nuEnd_eq Z.W u hi, GlobalTheory.GO.ChSrc.trueWt_eq, GlobalTheory.GO.ChSrc.trueWt_eq] at this
  have h₁ := hJ _ _ _ _ hR'
  rw [funext hth] at h₁
  set d : Z.X.Tau → Z.X.K := fun τ => Z.X.emb τ ((LinearEquiv.det γ.1 : Z.X.Eˣ) : Z.X.E) with hd
  set d' : Z.X.Tau → Z.X.K := fun τ => Z.X.emb τ ((LinearEquiv.det γ'.1 : Z.X.Eˣ) : Z.X.E) with hd'
  have d0 : ∀ τ, d τ ≠ 0 := fun τ => (map_ne_zero _).2 (Units.ne_zero _)
  have d0' : ∀ τ, d' τ ≠ 0 := fun τ => (map_ne_zero _).2 (Units.ne_zero _)
  have key := jetOp_pull A _ _ _ hV γ γ' _ hG _ (A.chiF _ _ N N')⁻¹
    ((∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) * ∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) (by
      rw [hchi, mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, Finset.prod_zpow, Finset.prod_zpow, map_mul, map_zpow₀,
        map_zpow₀, map_prod, map_prod]
      rfl) h₁ (hJ _ _ _ _ hR)
  unfold stepT thDistC Amb.jetK
  rw [if_pos hR'.2.2.2, if_pos hR.2.2.2, funext hth, key, hmu _ γ N fr hR.1, hmu _ γ' N' fr' hR.2.1, smul_smul,
    LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  have e1 : (∏ τ, d τ ^ (-ez τ)) * (∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) *
      ∏ τ, d τ ^ ((nuLast Z.W u i τ : ℤ) - (Z.W.lamTrue u i τ).detShift) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [(weights Z.W u hi τ (hez τ)).1, ← zpow_add₀ (d0 τ), ← zpow_add₀ (d0 τ)]
    ring_nf
    exact zpow_zero _
  have e2 : (∏ τ, d' τ ^ (-ez τ))⁻¹ * (∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) *
      ∏ τ, d' τ ^ (Z.W.lamTrue u (i + 1) τ).detShift = 1 := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [(weights Z.W u hi τ (hez τ)).2, ← zpow_neg, ← zpow_add₀ (d0' τ), ← zpow_add₀ (d0' τ)]
    ring_nf
    exact zpow_zero _
  rw [mul_inv]
  generalize muInvDet sel _ _ _ N fr = p
  generalize (muInvDet sel _ _ _ N' fr')⁻¹ = p'
  calc _ = ((∏ τ, d τ ^ (-ez τ)) * (∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) *
      ∏ τ, d τ ^ ((nuLast Z.W u i τ : ℤ) - (Z.W.lamTrue u i τ).detShift)) * ((∏ τ, d' τ ^ (-ez τ))⁻¹ *
        (∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) * ∏ τ, d' τ ^ (Z.W.lamTrue u (i + 1) τ).detShift) * (p * p') := by ring
    _ = _ := by rw [e1, e2, one_mul, one_mul]
