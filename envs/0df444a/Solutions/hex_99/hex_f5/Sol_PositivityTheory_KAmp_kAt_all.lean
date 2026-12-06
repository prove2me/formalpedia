-- Prove2me | solution 1 for PositivityTheory.KAmp.kAt_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:47:24.796998+00:00
-- url     : https://prove2.me/submissions/ab050ecf-6552-48f7-8cd1-07f90d061de7

import Mathlib
import Definitions.hex_a0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCountStatement
import Definitions.hex_32.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInputStatement
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_c7.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_A12
import Definitions.hex_1e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAmpleOfGenTwist
import Definitions.hex_fc.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistVanish
import Definitions.hex_4b.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenKoszulStep
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_42.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanScheme
import Definitions.hex_fd.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGeneratedCechTieX
import Definitions.hex_07.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNefF
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Definitions.hex_a7.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubalgebraOfInvMem
import Definitions.hex_08.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_SegreJoinGeneration_GeneratesOverSegreJoinTwist
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_T_kleiman_genericPointSectionInput
import Theorems.hex_86.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefProductNonneg_unfolding_matrix_of_form_311f29a12610
import Theorems.hex_e4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechZerothCohomologySections_proof_666dbd5f83b0
import Theorems.hex_17.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPoint_proof_36cd01184c2a
import Theorems.hex_62.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_full_f8ebecc6ab06
import Theorems.hex_84.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_LineBundle_tpow_toSubSystem_99110f33f8cb
import Theorems.hex_9d.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefProductNonneg_assembled_e8e2ea474f68
import Theorems.hex_e4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PointGenerated_proof_66102a22e900
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_f2.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_RestrictQuot_proof_c9a9d1e661b6
import Theorems.hex_7d.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_proof_16e6dc336e3c
import Theorems.hex_56.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_proof_d94c101ca059
import Theorems.hex_5f.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_assembled_7163f01f5a72
import Theorems.hex_19.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseRealises_proof_972fc64f6d1c
import Theorems.hex_ab.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BundleOfDeg_full_327da50055ec
import Theorems.hex_2b.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GraphModel_full_14c7dcdb577f
import Theorems.hex_18.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelDimEq_full_4535df9d3339
import Theorems.hex_b6.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelDim_proof_63f25e2b2deb
import Theorems.hex_33.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionCount_equiv_0213a81d2098
import Theorems.hex_9f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_VeryAmpleModel_proof_a4a90791b387
import Theorems.hex_79.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_VeryAmpleNefPlusAmple_equiv_a86fac498c7d
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleEmbed_Sections_proof_7d06fa57fdb3
import Theorems.hex_39.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_assembled_3d515e52b99e
import Theorems.hex_24.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_of_isHomogeneous_046c5887f5b7
import Theorems.hex_b1.hex_6b.Thm_PositivityTheory_HtPt_Ktw_a18
import Theorems.hex_a1.hex_97.Thm_PositivityTheory_HtPt_Ktw_a28
import Theorems.hex_6d.hex_6e.Thm_PositivityTheory_HtPt_Ktw_a29
import Theorems.hex_d0.hex_d5.Thm_PositivityTheory_HtPt_Ktw_a39
import Theorems.hex_f2.hex_a6.Thm_PositivityTheory_HtPt_Ktw_a43
import Theorems.hex_d5.hex_e6.Thm_PositivityTheory_HtPt_Ktw_a48
import Theorems.hex_27.hex_da.Thm_PositivityTheory_HtPt_Ktw_a49
import Theorems.hex_35.hex_cc.Thm_PositivityTheory_HtPt_Ktw_a5
import Theorems.hex_43.hex_7f.Thm_PositivityTheory_HtPt_Ktw_a50
import Theorems.hex_1e.hex_a6.Thm_PositivityTheory_HtPt_Ktw_a55
import Theorems.hex_5b.hex_7c.Thm_PositivityTheory_HtPt_Ktw_a61
import Theorems.hex_0b.hex_c1.Thm_PositivityTheory_HtPt_Ktw_a62
import Theorems.hex_6a.hex_85.Thm_PositivityTheory_HtPt_Ktw_a65
import Theorems.hex_6d.hex_49.Thm_PositivityTheory_HtPt_Ktw_a66
import Theorems.hex_75.hex_16.Thm_PositivityTheory_HtPt_Ktw_a69
import Theorems.hex_c1.hex_ff.Thm_PositivityTheory_HtPt_Ktw_a71
import Theorems.hex_4a.hex_06.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_VeryAmpleEq_full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section ChartFacts
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end ChartFacts
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section AmpleExample
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end AmpleExample
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section Poly
variable (S : Type u) [CommRing S] (N : ℕ)
variable {S N}
end Poly
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section Charts
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  (x : Fin (N + 1) → Ω)
end Charts
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section Charts
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  (x : Fin (N + 1) → Ω)
variable {x}
end Charts
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section ChartFacts
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end ChartFacts
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section Cone
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω]
variable {N : ℕ} (x : Fin (N + 1) → Ω)
end Cone
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a51 :
    GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.HilbW.Statement.{0, 0} := open GroundTheory.Heights₂.Heights.Kleiman in by
  intro k _ Ω _ _ N x Nb pp e hNb hpp
  obtain ⟨r, h, hh⟩ := hNb
  obtain ⟨j, hXj⟩ := hpp.relevant
  have hj : x j ≠ 0 := by
    intro h0
    apply hXj
    apply hpp.le
    rw [primeOf_eq, RingHom.mem_ker, cone_of_isHomogeneous x (MvPolynomial.isHomogeneous_X k j)]
    simp [h0]
  obtain ⟨hP, hPy⟩ := PrimeFiltration.Point.proof k Ω N x pp hpp.isPrime hpp.homog hpp.le j hj hXj
  obtain ⟨K', _, _, ψ, hker⟩ : ∃ (K' : Type) (_ : Field K') (_ : Algebra k K')
      (ψ : chartRing k x (singleChart hj) →ₐ[k] K'), RingHom.ker ψ = chartPrime pp hj := by
    let R := chartRing k x (singleChart hj)
    let P := chartPrime pp hj
    haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    refine ⟨FractionRing (R ⧸ P), inferInstance, inferInstance,
      (IsScalarTower.toAlgHom k (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mkₐ k P), ?_⟩
    ext z
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [← map_zero (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))),
      (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))).eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hy : primeOf (fun i => ψ (ratio hj i)) = pp := hPy K' ψ hker
  have hxy : ∀ i, ψ (ratio hj i) ≠ 0 → x i ≠ 0 := by
    intro i hi h0
    apply hi
    have h1 : ratio (S := k) hj i = 0 := Subtype.ext (by simp [ratio, h0])
    rw [h1, map_zero]
  have hy0 : (fun i => ψ (ratio hj i)) ≠ 0 := by
    intro h0
    have h1 : ratio (S := k) hj j = 1 := Subtype.ext (by simp [ratio, hj])
    have h2 : ψ (ratio hj j) = 0 := congrFun h0 j
    rw [h1, map_one] at h2
    exact one_ne_zero h2
  obtain ⟨Q', ρ, hρ, hQ'h, -⟩ :=
    Restriction.proof k Ω N x Nb r h hh pp hpp.isPrime hpp.homog hpp.le j hj hXj K' ψ hker hxy
  have hle : primeOf x ≤ primeOf (fun i => ψ (ratio hj i)) := hy ▸ hpp.le
  have hpow : ∀ m : ℕ, ∃ ρm : Ω → K',
      RestrictData (Nb.tpow m).toSubSystem hxy (Q'.tpow m).toSubSystem ρm := by
    intro m
    induction m with
    | zero =>
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem]
      exact RestrictTwist.proof.1 k Ω N x K' (fun i => ψ (ratio hj i)) hxy hle 0
    | succ n ih =>
      obtain ⟨ρn, hn⟩ := ih
      obtain ⟨ρ', h'⟩ := RestrictTwist.proof.2 k Ω N x K' (fun i => ψ (ratio hj i)) hxy (Nb.tpow n) Nb (Q'.tpow n) Q' ρn ρ hn hρ
      refine ⟨ρ', ?_⟩
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem]
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem] at h'
      exact h'
  have hsub : IsSubvar (fun i => ψ (ratio hj i)) pp e := ⟨hpp.isPrime, hpp.homog, hy.le, hpp.relevant, hpp.dim⟩
  have hsub' : IsSubvar (fun i => ψ (ratio hj i)) (primeOf (S := k) (fun i => ψ (ratio hj i))) e := by rw [hy]; exact hsub
  obtain ⟨hsubh, hnum⟩ := a49 k K' N (fun i => ψ (ratio hj i)) Q' r (ρ ∘ h) hQ'h e hsub'
  have hres := a5 k Ω N x K' (fun i => ψ (ratio hj i)) hxy hle pp e hsub (fun _ => Nb) (fun _ => Q') (fun _ => ρ) (fun _ => hρ)
  have hI0 : (interNum pp fun _ : Fin e => Nb.toSubSystem) =
      interNum (primeOf (ρ ∘ h)) fun _ : Fin e => twistSys k (ρ ∘ h) 1 := by
    rw [← hres, ← hnum, hy]
  have hdim : ∀ m : ℕ, Module.finrank k ((twistMul Nb.toSubSystem m 0).quotH
      ((twistMul Nb.toSubSystem m 0).twist (idealSys x pp)) 0) =
      Module.finrank k (twistSys k (ρ ∘ h) m).secs := by
    intro m
    obtain ⟨ρm, hm⟩ := hpow m
    obtain ⟨e1⟩ := PrimeFiltration.RestrictQuot.proof k Ω N x pp hpp.isPrime hpp.homog hpp.le j hj hXj
      K' ψ hker hxy (Nb.tpow m) (Q'.tpow m) ρm hm 0 0
    obtain ⟨e2⟩ := CechZerothCohomologySections.proof k K' N (fun i => ψ (ratio hj i)) K' ((Q'.tpow m).toSubSystem.twist (twistSys k (fun i => ψ (ratio hj i)) 0)) hy0
    have h3 := VeryAmpleEmbed.Sections.proof k K' N (fun i => ψ (ratio hj i)) Q' r (ρ ∘ h) hy0 hQ'h m
    have h4 : twistMul Nb.toSubSystem m 0 = (Nb.tpow m).toSubSystem.twist (twistSys k x 0) := by
      rw [LineBundle.tpow_toSubSystem]
      rfl
    rw [h4, e1.finrank_eq, e2.finrank_eq, SubSystem.twist_twistSys_zero, LineBundle.tpow_toSubSystem, h3]
  rcases e with _ | e
  · obtain ⟨-, hev1, hev2⟩ := HilbertPoint.proof k K' r (ρ ∘ h) hsubh
    have hpt := a50 k K' r (ρ ∘ h) hsubh (fun _ => twistSys k (ρ ∘ h) 1)
    refine ⟨0, ?_⟩
    filter_upwards [hev1, hev2] with m h1 h2
    rw [hdim m, h2, h1, hI0, hpt]
    simp
  · obtain ⟨⟨C, hC⟩, -, hev2⟩ := HilbertPositive.full k K' r (ρ ∘ h) (e + 1) (by omega) hsubh
    have htie := a29 k K' r (ρ ∘ h) (e + 1) (primeOf (ρ ∘ h)) (fun _ => 1) hsubh
    have hI : (interNum pp fun _ : Fin (e + 1) => Nb.toSubSystem) =
        GroundTheory.Heights₂.Heights.NumbersDVR.intNum k (primeOfOne (ρ ∘ h)) fun (_ : Fin (e + 1)) (_ : Unit) => (1 : ℤ) := by
      rw [hI0]
      exact htie
    refine ⟨C, ?_⟩
    filter_upwards [hC, hev2, Filter.eventually_gt_atTop 0] with m h1 h2 hm
    rw [hdim m, h2, hI]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc _ ≤ C * (m : ℝ) ^ (e + 1 - 1) := h1
      _ = C * (m : ℝ) ^ (e + 1) / m := by
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a63 (hR : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.Kleiman.NefProductNonneg.Statement.{0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.NefProductNonneg.assembled a39 a43 a48 a51 hR (a55 hR) a61 a62
    GroundTheory.Heights₂.Heights.Kleiman.PointGenerated.proof
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a64 (hR : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.NefProductNonneg.Statement :=
  GroundTheory.Heights₂.Heights.ForSecondHalf.NefProductNonneg.unfolding_matrix_of_form a28 (a63 hR)
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a72 (hR : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleNefPlusAmple.Statement.{0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleNefPlusAmple.assembled a39 a43 a48 a51 hR (a55 hR) a61 a62
    GroundTheory.Heights₂.Heights.Kleiman.PointGenerated.proof
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a73 (hR : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.VeryAmpleNefPlusAmple.Statement :=
  (GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.VeryAmpleNefPlusAmple.equiv
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BundleOfDeg.full a65 a71
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelDimEq.full).mp (a72 hR)
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a77 (hR : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.SectionCount.Statement := (GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionCount.equiv
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GraphModel.full
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BundleOfDeg.full
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelDim.proof
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseRealises.proof a66
    (GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.VeryAmpleModel.proof
      PositivityTheory.HtPt.KtwS.SectionsOverLocalization.VeryAmpleEq.full a69) a18).mp
    (GroundTheory.Heights₂.Heights.Kleiman.SectionCount.assembled a39 a43 a48 a51 hR)
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
theorem k_twins : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0} → NefProductNonneg.Statement ∧ VeryAmpleNefPlusAmple.Statement ∧ SectionCount.Statement :=
  fun hR => ⟨a64 hR, a73 hR, a77 hR⟩
end PositivityTheory.HtPt.Ktw
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0} → NefProductNonneg.Statement ∧ VeryAmpleNefPlusAmple.Statement ∧ SectionCount.Statement := by
  first | exact @PositivityTheory.HtPt.Ktw.k_twins | exact PositivityTheory.HtPt.Ktw.k_twins
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.kleiman_input_nef_ample_section_count : GroundTheory.Heights₂.Heights.Kleiman.GenericPointSectionInput.Statement.{0, 0} → NefProductNonneg.Statement ∧ VeryAmpleNefPlusAmple.Statement ∧ SectionCount.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count | exact GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count | (intros; apply GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KAmp
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsNef IsGenerated KAt baseDeg)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization (segreJoin)
theorem solution (d : ℕ) : KAt d := by
  exact (GlobalTheory.T.kleiman_input_nef_ample_section_count GlobalTheory.T.kleiman_genericPointSectionInput).2.1 d
