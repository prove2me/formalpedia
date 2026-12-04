-- Prove2me | solution 1 for GlobalTheory.SS.frobenius_on_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:30.553484+00:00
-- url     : https://prove2.me/submissions/c3b199b6-1d0a-49fe-a2ac-f55fcc55b621

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfSurjective
import Definitions.hex_33.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusAbelianQuotientPDivisibleSmoothGroupStatement
import Definitions.hex_96.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobGPowAndClosedSubgroup
import Definitions.hex_3c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobGSplitTorusPow
import Definitions.hex_de.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPowOfFix
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_81.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionPullbackPowerLocusLeStatement
import Definitions.hex_99.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsImage
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionAbelianVarietyLeConstMulPowStatement
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolyNormSqRootsStatement
import Definitions.hex_92.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobeniusOnTorsion
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_SS_FrobTorsion_polyPt_comp
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d8.hex_82.Thm_GlobalTheory_AbelianImage_isMonHom_of_comp_mono
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c5.hex_08.Thm_GlobalTheory_DivisiblePart_exists_divisiblePart
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_83.hex_ad.Thm_GlobalTheory_SS_AmpSub_ampleCub_pull_and_pullPow
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_71.hex_7f.Thm_GlobalTheory_SS_FrobLB_frob_pullPow
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_fc.hex_10.Thm_GlobalTheory_SS_FrobSub_isMonHom_pow
import Theorems.hex_f5.hex_7a.Thm_GlobalTheory_SS_FrobSub_pow_comm_hom
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_SS_frobG_pow_and_closed_subgroup
import Theorems.hex_c2.hex_cd.Thm_GlobalTheory_SS_frobG_splitTorus_pow
import Theorems.hex_a6.hex_dd.Thm_GlobalTheory_T_exists_torus_abelian_quotient_p_divisible_smooth_group
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_82.hex_6f.Thm_GlobalTheory_splitTorus_hom_proper_trivial_field
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
namespace GlobalTheory.SS.FrobTorsion
variable {S : Scheme.{0}}
private theorem isClosedImmersion_of_isPullback_unit {k : Type} [Field k] {T N B : Over (Sp k)} [GrpObj B] [IsSeparated B.hom]
    (i : T ⟶ N) (q : N ⟶ B) (h : IsPullback i (toUnit T) q η[B]) : IsClosedImmersion i.left := by
  have hη : IsClosedImmersion (η[B]).left := by
    have : IsClosedImmersion ((η[B]).left ≫ B.hom) := by
      rw [Over.w]
      exact (inferInstance : IsClosedImmersion (𝟙 (Sp k)))
    exact IsClosedImmersion.of_comp _ B.hom
  have h' : IsPullback i.left (toUnit T).left q.left (η[B]).left := h.map (Over.forget (Sp k))
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h'.flip hη
private theorem eq_of_comp_mono_eq {k : Type} [Field k] {N G : Over (Sp k)} [GrpObj N] [GrpObj G] (ν : N ⟶ G) [Mono ν]
    {x y : 𝟙_ (Over (Sp k)) ⟶ N} (h : x ≫ ν = y ≫ ν) : x = y := by
  exact (cancel_mono ν).1 h
end GlobalTheory.SS.FrobTorsion
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory.SS.FrobTorsion
namespace GlobalTheory.SS
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (p l : ℕ) [Fact p.Prime] [CharP k p], l.Prime → l ≠ p → ∀ (G : Over (Sp k)) [GrpObj G], SmConn G → ∀ (g : ℕ), SmoothOfRelativeDimension g G.hom → ∀ (L : LB G.left), AmpleCub G L → ∀ (F : End G) (q : ℕ), 2 ≤ q → FrobG G F q → ∃ (t a m C : ℕ) (P : Polynomial ℤ) (W : Subgroup (𝟙_ (Over (Sp k)) ⟶ G)), 1 ≤ m ∧ (∀ β : ℂ, Polynomial.aeval β P = 0 → ‖β‖ < (q : ℝ) ^ m) ∧ (∀ x ∈ W, x ≫ (show G ⟶ G from F ^ m) = x ^ (q ^ m)) ∧ (∀ n, Finite {x : (𝟙_ (Over (Sp k)) ⟶ G) // x ^ l ^ n = 1} ∧ Nat.card {x : (𝟙_ (Over (Sp k)) ⟶ G) // x ^ l ^ n = 1} ≤ C * l ^ (n * (t + 2 * a)) ∧ Nat.card {x : W // x ^ l ^ n = 1} ≤ C * l ^ (n * t)) ∧ (∀ (x : (𝟙_ (Over (Sp k)) ⟶ G)) n, x ^ l ^ n = 1 → polyPt (F ^ m) P x ∈ W) ∧ (g ≤ t + a → Nonempty (TorusExtension G)) := by
  intro k _ _ p l _ _ hl hlp G _ hG g hg L hL F q hq hF
  have : IsCommMonObj G := hG.1
  letI : CommGroup (𝟙_ (Over (Sp k)) ⟶ G) := Hom.commGroup
  obtain ⟨N, _, ν, hN, hν, hνci, hdiv, hlift, hFlift, hdimN⟩ :=
    GlobalTheory.DivisiblePart.exists_divisiblePart k p G hG
  have := hν
  have := hνci
  have : IsCommMonObj N := hN.1
  letI : CommGroup (𝟙_ (Over (Sp k)) ⟶ N) := Hom.commGroup
  have hFhom : IsMonHom (show G ⟶ G from F) := hF.1
  obtain ⟨F', hF', hF'ν⟩ := hFlift F hF.1
  have := hF'
  have hνmono : Mono ν := by
    have : Mono ν.left := inferInstance
    exact (Over.forget _).mono_of_mono_map this
  let F'e : End N := F'
  obtain ⟨g', hg', hgiso⟩ := hdimN g hg
  obtain ⟨X, _, _, _, B, _, i, qB, hqB, hB, hdimB⟩ := GlobalTheory.T.exists_torus_abelian_quotient_p_divisible_smooth_group k p N hN hdiv
  obtain ⟨a, ha, hga⟩ := hdimB g' hg'
  have hFN : FrobG N F' q :=
    (GlobalTheory.SS.frobG_pow_and_closed_subgroup k G hG F q hF).2 N ν F' hν hνci hF' hF'ν
  obtain ⟨hi_hom, hq_hom, hq_flat, hq_surj, hq_aff, hq_pb, _⟩ := id hqB
  have := hi_hom
  have := hq_hom
  have : IsProper B.hom := hB.proper
  have htriv : i ≫ F' ≫ qB = toUnit _ ≫ η[B] :=
    GlobalTheory.splitTorus_hom_proper_trivial_field k X B (i ≫ F' ≫ qB) inferInstance
  let F'' : splitTorus (Sp k) X ⟶ splitTorus (Sp k) X :=
    hq_pb.lift (i ≫ F') (toUnit _) (by rw [Category.assoc, htriv])
  have hF''i : F'' ≫ i = i ≫ F' := hq_pb.lift_fst _ _ _
  have : Mono η[B] := ⟨fun a b _ => toUnit_unique a b⟩
  have hi_mono : Mono i := hq_pb.mono_fst_of_mono
  have : IsMonHom (F'' ≫ i) := by rw [hF''i]; infer_instance
  have hF''hom : IsMonHom F'' := GlobalTheory.AbelianImage.isMonHom_of_comp_mono F'' i
  have : IsClosedImmersion i.left := isClosedImmersion_of_isPullback_unit i qB hq_pb
  have hFT : FrobG (splitTorus (Sp k) X) F'' q :=
    (GlobalTheory.SS.frobG_pow_and_closed_subgroup k N hN F' q hFN).2 _ i F'' hi_hom inferInstance hF''hom hF''i
  obtain ⟨m1, hm1, hpow1⟩ := GlobalTheory.SS.frobG_splitTorus_pow k X F'' q hFT
  have hLN : AmpleCub N (L.pull ν.left) :=
    (GlobalTheory.SS.AmpSub.ampleCub_pull_and_pullPow (Sp k) G L hL).1 N ν hν hνci
  obtain ⟨m2, hm2, hpow2⟩ := GlobalTheory.SS.FrobLB.frob_pullPow k N hN F' q hFN (L.pull ν.left) hLN.1
  have hM : 1 ≤ m1 * m2 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hEhom : IsMonHom (show N ⟶ N from F'e ^ (m1 * m2)) := GlobalTheory.SS.FrobSub.isMonHom_pow N F' hF' (m1 * m2)
  have hQ : 2 ≤ q ^ (m1 * m2) := le_trans hq (Nat.le_self_pow (by omega) q)
  have hE : PullPow (show N ⟶ N from F'e ^ (m1 * m2)).left (L.pull ν.left) ((q ^ (m1 * m2) : ℕ) : ℤ) := by
    have h := hpow2 m1
    rw [show m2 * m1 = m1 * m2 from Nat.mul_comm _ _] at h
    rw [Nat.cast_pow]
    exact h
  have hiE : i ≫ (show N ⟶ N from F'e ^ (m1 * m2)) = i ^ (q ^ (m1 * m2)) := by
    rw [← GlobalTheory.SS.FrobSub.pow_comm_hom i F' F'' hF''i (m1 * m2), hpow1 m2, MonObj.pow_comp, Category.id_comp]
  obtain ⟨a', C, P, ha'le, hroots, hbounds, hfix⟩ :=
    core k N hN X B i qB hqB hB (L.pull ν.left) hLN (show N ⟶ N from F'e ^ (m1 * m2)) (q ^ (m1 * m2)) hQ hE hiE a ha
  have hcomm : (show N ⟶ N from F'e ^ (m1 * m2)) ≫ ν = ν ≫ (show G ⟶ G from F ^ (m1 * m2)) :=
    GlobalTheory.SS.FrobSub.pow_comm_hom ν F F' hF'ν (m1 * m2)
  have hFM : IsMonHom (show G ⟶ G from F ^ (m1 * m2)) := GlobalTheory.SS.FrobSub.isMonHom_pow G F hF.1 (m1 * m2)
  let W : Subgroup (𝟙_ (Over (Sp k)) ⟶ G) :=
    { carrier := {x | x ≫ (show G ⟶ G from F ^ (m1 * m2)) = x ^ (q ^ (m1 * m2))}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [MonObj.mul_comp, hx, hy, mul_pow]
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        rw [MonObj.one_comp, one_pow]
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [GrpObj.inv_comp, hx, inv_pow] }
  have hlk : ∀ n : ℕ, ((l ^ n : ℕ) : k) ≠ 0 := by
    intro n h
    rw [Nat.cast_pow] at h
    have h1 : ((l : ℕ) : k) = 0 := pow_eq_zero_iff'.mp h |>.1
    rw [CharP.cast_eq_zero_iff k p] at h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp h1).symm
  have hcop : ∀ n : ℕ, (l ^ n).Coprime p := fun n =>
    Nat.Coprime.pow_left n ((Nat.coprime_primes hl (Fact.out)).2 hlp)
  have hlpos : ∀ n : ℕ, l ^ n ≠ 0 := fun n => pow_ne_zero n hl.ne_zero
  have hlift' : ∀ (x : 𝟙_ (Over (Sp k)) ⟶ G) (n : ℕ), x ^ l ^ n = 1 →
      ∃ y : 𝟙_ (Over (Sp k)) ⟶ N, y ≫ ν = x ∧ y ^ l ^ n = 1 := by
    intro x n hx
    obtain ⟨y, hy⟩ := hlift x (l ^ n) (hcop n) (hlpos n) hx
    refine ⟨y, hy, eq_of_comp_mono_eq ν ?_⟩
    rw [MonObj.pow_comp, hy, hx, MonObj.one_comp]
  refine ⟨Module.finrank ℤ X, a', m1 * m2, C, P, W, hM, ?_, fun x hx => hx, ?_, ?_, ?_⟩
  · intro β hβ
    have := hroots β hβ
    push_cast at this
    exact this
  · intro n
    obtain ⟨⟨hfinN, hcardN⟩, hfinF, hcardF⟩ := hbounds (l ^ n) (hlk n)
    let f1 : {y : 𝟙_ (Over (Sp k)) ⟶ N // y ^ l ^ n = 1} → {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ l ^ n = 1} :=
      fun y => ⟨y.1 ≫ ν, by rw [← MonObj.pow_comp, y.2, MonObj.one_comp]⟩
    have hf1 : Function.Surjective f1 := by
      intro x
      obtain ⟨y, hy, hyn⟩ := hlift' x.1 n x.2
      exact ⟨⟨y, hyn⟩, Subtype.ext hy⟩
    let f2 : {y : 𝟙_ (Over (Sp k)) ⟶ N // y ≫ (show N ⟶ N from F'e ^ (m1 * m2)) = y ^ (q ^ (m1 * m2)) ∧ y ^ l ^ n = 1} →
        {x : W // x ^ l ^ n = 1} :=
      fun y => ⟨⟨y.1 ≫ ν, by
          show (y.1 ≫ ν) ≫ (show G ⟶ G from F ^ (m1 * m2)) = (y.1 ≫ ν) ^ (q ^ (m1 * m2))
          rw [Category.assoc, ← hcomm, ← Category.assoc, y.2.1, MonObj.pow_comp]⟩, by
        apply Subtype.ext
        rw [SubgroupClass.coe_pow]
        show (y.1 ≫ ν) ^ l ^ n = 1
        rw [← MonObj.pow_comp, y.2.2, MonObj.one_comp]⟩
    have hf2 : Function.Surjective f2 := by
      intro x
      have hxn : (x.1 : 𝟙_ (Over (Sp k)) ⟶ G) ^ l ^ n = 1 := by
        rw [← SubgroupClass.coe_pow, x.2]
        rfl
      obtain ⟨y, hy, hyn⟩ := hlift' x.1.1 n hxn
      have hyE : y ≫ (show N ⟶ N from F'e ^ (m1 * m2)) = y ^ (q ^ (m1 * m2)) := by
        apply eq_of_comp_mono_eq ν
        rw [Category.assoc, hcomm, ← Category.assoc, hy, MonObj.pow_comp, hy]
        exact x.1.2
      exact ⟨⟨y, hyE, hyn⟩, Subtype.ext (Subtype.ext hy)⟩
    have : Finite {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ l ^ n = 1} := Finite.of_surjective f1 hf1
    refine ⟨inferInstance, ?_, ?_⟩
    · calc Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ l ^ n = 1}
          ≤ Nat.card {y : 𝟙_ (Over (Sp k)) ⟶ N // y ^ l ^ n = 1} := Nat.card_le_card_of_surjective f1 hf1
        _ ≤ C * (l ^ n) ^ (Module.finrank ℤ X + 2 * a') := hcardN
        _ = C * l ^ (n * (Module.finrank ℤ X + 2 * a')) := by rw [← pow_mul]
    · calc Nat.card {x : W // x ^ l ^ n = 1}
          ≤ Nat.card {y : 𝟙_ (Over (Sp k)) ⟶ N //
              y ≫ (show N ⟶ N from F'e ^ (m1 * m2)) = y ^ (q ^ (m1 * m2)) ∧ y ^ l ^ n = 1} :=
            Nat.card_le_card_of_surjective f2 hf2
        _ ≤ C * (l ^ n) ^ Module.finrank ℤ X := hcardF
        _ = C * l ^ (n * Module.finrank ℤ X) := by rw [← pow_mul]
  · intro x n hx
    obtain ⟨y, hy, _⟩ := hlift' x n hx
    show polyPt (F ^ (m1 * m2)) P x ≫ (show G ⟶ G from F ^ (m1 * m2)) = (polyPt (F ^ (m1 * m2)) P x) ^ (q ^ (m1 * m2))
    rw [← hy, ← polyPt_comp ν (F'e ^ (m1 * m2)) (F ^ (m1 * m2)) hcomm P y, Category.assoc, ← hcomm,
      ← Category.assoc, hfix y, MonObj.pow_comp]
  · intro hle
    have hgg : g ≤ g' := by omega
    have := hgiso hgg
    have : QuasiCompact qB.left := inferInstance
    let T : TorusExtension N :=
      { X := X, B := B, isAbelian := hB, q := qB, q_hom := hq_hom, q_flat := hq_flat,
        q_surjective := hq_surj, q_quasiCompact := inferInstance, i := i, i_hom := hi_hom, isKernel := hq_pb }
    exact ⟨torusExtOfIso (asIso ν) T⟩
end GlobalTheory.SS
