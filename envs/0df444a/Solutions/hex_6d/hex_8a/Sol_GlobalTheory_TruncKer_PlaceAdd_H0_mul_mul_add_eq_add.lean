-- Prove2me | solution 1 for GlobalTheory.TruncKer.PlaceAdd.H0_mul_mul_add_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:49.087619+00:00
-- url     : https://prove2.me/submissions/491d5929-da9c-4ae1-964a-669ec5df1275

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelicStatement
import Definitions.hex_41.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyPlaceAdditive
import Theorems.hex_8a.hex_84.Thm_GlobalTheory_TruncKer_PlaceAdd_iwAbs_four
import Theorems.hex_c3.hex_21.Thm_GlobalTheory_TruncKer_PlaceAdd_isIwasawa
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_AdelicU_mem_levelAll
import Theorems.hex_35.hex_05.Thm_GlobalTheory_AdelicU_range_embAt
import Theorems.hex_95.hex_2f.Thm_GlobalTheory_Cusp_IsoFlag_mem_par_adelic
import Theorems.hex_55.hex_f5.Thm_GlobalTheory_Doubling_iwAbs_pos
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_GLDoubling_isIwasawa
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_RegSW_HasIw_isIwasawa
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open scoped NNReal
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.PlaceAdd
variable {D : D7} {V : HSp D} {Φ : WittFrame V} {L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
  {a : GL (Fin V.rank) (TensorProduct D.host.F (AF D.host.F) D.host.E)}
namespace GlobalTheory.TruncKer.PlaceAdd
theorem _root_.solution (hg : Φ.IsGood D.sp.cm L a) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (w : GA D V) {y z : GA D V}
    (hy : y ∈ atPts D.sp.cm.sig V.gram S) (hz : z ∈ awayPts D.sp.cm.sig V.gram S) (i : Fin (wittIndex V)) :
    H0 Φ (levelAll D.sp.cm.sig V.gram L a) (w * (y * z)) i + H0 Φ (levelAll D.sp.cm.sig V.gram L a) w i =
      H0 Φ (levelAll D.sp.cm.sig V.gram L a) (w * y) i + H0 Φ (levelAll D.sp.cm.sig V.gram L a) (w * z) i := by
  let e : GA D V →* GA D V := (embAt D.sp.cm.sig V.gram S).comp (projAt D.sp.cm.sig V.gram S)
  have hm : ∀ g, e g ∈ atPts D.sp.cm.sig V.gram S := fun g => embAt_mem _ _ S _
  have hA : ∀ g u, projArch D.sp.cm.sig V.gram u (e g) = 1 := fun g =>
    mem_finPts_iff_forall.1 (mem_atPts.1 (hm g)).1
  have hF : ∀ g v, proj D.sp.cm.sig V.gram v (e g) = proj D.sp.cm.sig V.gram v g ∨
      proj D.sp.cm.sig V.gram v (e g) = 1 := fun g v => by
    by_cases hv : v ∈ S
    · exact .inl (proj_embAt _ _ S _ ⟨v, hv⟩)
    · exact .inr ((mem_atPts.1 (hm g)).2 v hv)
  have key := iwAbs_four (isIwasawa hg i) e (fun p hp => IsoFlag.mem_par_adelic.2
      ⟨fun u => by rw [hA]; exact one_mem _, fun v => by
        rcases hF p v with h | h <;> rw [h]
        exacts [(IsoFlag.mem_par_adelic.1 hp).2 v, one_mem _]⟩)
    (fun k hk => mem_levelAll.2 ⟨fun v => by
        rcases hF k v with h | h <;> rw [h]
        exacts [(mem_levelAll.1 hk).1 v, one_mem _], fun u => by rw [hA]; exact one_mem _⟩)
    (fun b c => commute_atPts_awayPts _ _ (hm b) (partAway D.sp.cm.sig V.gram S c).2) w (y := y) (z := z)
    (by
      obtain ⟨x, rfl⟩ := (range_embAt D.sp.cm.sig V.gram S).ge hy
      exact congrArg (embAt D.sp.cm.sig V.gram S) (projAt_embAt _ _ S x))
    (by
      have : projAt D.sp.cm.sig V.gram S z = 1 := funext fun v => mem_awayPts.1 hz v v.2
      exact (congrArg (embAt D.sp.cm.sig V.gram S) this).trans (map_one _))
  have n : ∀ x, ((Doubling.iwAbs (absChi Φ i) (levelAll D.sp.cm.sig V.gram L a) x : ℝ≥0) : ℝ) ≠ 0 := fun x =>
    NNReal.coe_ne_zero.2 (Doubling.iwAbs_pos _ _ x).ne'
  change Real.log _ + Real.log _ = Real.log _ + Real.log _
  rw [← Real.log_mul (n _) (n _), ← Real.log_mul (n _) (n _), ← NNReal.coe_mul, ← NNReal.coe_mul, key]
end GlobalTheory.TruncKer.PlaceAdd
