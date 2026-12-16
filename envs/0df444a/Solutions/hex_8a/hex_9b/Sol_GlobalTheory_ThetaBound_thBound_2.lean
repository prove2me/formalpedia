-- Prove2me | solution 2 for GlobalTheory.ThetaBound.thBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:34.721558+00:00
-- url     : https://prove2.me/submissions/ba727bf2-a9d1-4f38-b7d2-a6474a783800

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_de.hex_31.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlacesStatement
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsExtAllModelsUniformised
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsThetaValData
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfCastDvd
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionFieldStatement
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
import Theorems.hex_a6.hex_c7.Thm_GlobalTheory_ThetaBound_bound_of_chBound
import Theorems.hex_3b.hex_f5.Thm_Formalism_L2_Indef_Tree_DepthTie_bar_bar
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_94.hex_6f.Thm_GlobalTheory_HalfGen_half_principal_and_split
import Theorems.hex_c1.hex_c3.Thm_GlobalTheory_PtTie_nrm_eq_nnW
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_52.hex_a3.Thm_GlobalTheory_T_harmonicValuationLowerBound_hostField_all_places
import Theorems.hex_13.hex_9d.Thm_GlobalTheory_TorsFac_bar_bar
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_12.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_DF_wtA_le
import Theorems.hex_79.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_DF_wtA_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ThetaBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons GlobalTheory.PlaceTop
namespace GlobalTheory.ThetaBound
theorem _root_.solution : ThBoundSt := by
  intro D T h j hj hinj EX hO w g hg la y
  obtain ⟨inst, hnab⟩ := h.nabPin j hj
  obtain ⟨Tc, io, e, ho, yI, hy, eta, heta, hq⟩ := y.2
  have hv : vAtV y g = nval Tc.V e (evI yI g) := by
    show y.1.1 g = _
    rw [hq]
    rfl
  rw [hv, ← nrm_eq_nnW D T h j hj hinj EX w]
  obtain ⟨-, hpi, -⟩ := HalfGen.half_principal_and_split D T.toCore h.toLawsCore.toLawsM EX
  have hbar : ∀ i, T.Q.H.bar (EX.piG i) = piBarO EX i := fun i => (hpi i).1
  have hn : ∀ i, EX.piG i * T.Q.H.bar (EX.piG i) = ((D.host.g i : ℕ) : 𝓞 D.host.E) := fun i => by
    have h2 : piBarO EX i * T.Q.H.bar (piBarO EX i) = _ := (hpi i).2
    rw [← h2, ← hbar, TorsFac.bar_bar, _root_.mul_comm]
  have h0 : ∀ i, EX.piG i ≠ 0 := fun i hi => by
    have := hn i
    rw [hi, zero_mul] at this
    exact (D.host.g_prime i).ne_zero (by exact_mod_cast this.symm)
  have hMe : T.Q.l.M = D.host.g 0 * D.host.g 1 := h.pins.2.1.1
  refine bound_of_chBound (T.Q.Xo j) T.Q.c (EX.piG 0 * EX.piG 1) (mul_ne_zero (h0 0) (h0 1)) ?_ (T.nab j) hnab la
    (wtA w) w.n (ramLoss D la w) ?_ Tc io e ho yI hy g hg
  · intro ℓ hp hd
    have p0 := D.host.g_prime 0
    have p1 := D.host.g_prime 1
    have hne := D.host.g_ne
    rw [hMe] at hd ⊢
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp p0).1 h1
      refine ⟨fun h2 => hne ?_, EX.piG 0, EX.piG 1, rfl, hn 0, by rw [hbar]; exact hO 0⟩
      rw [pow_two] at h2
      exact (Nat.prime_dvd_prime_iff_eq p0 p1).1 (Nat.dvd_of_mul_dvd_mul_left p0.pos h2)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp p1).1 h1
      refine ⟨fun h2 => hne ?_, EX.piG 1, EX.piG 0, _root_.mul_comm _ _, hn 1, by rw [hbar]; exact hO 1⟩
      rw [pow_two] at h2
      exact ((Nat.prime_dvd_prime_iff_eq p1 p0).1 (Nat.dvd_of_mul_dvd_mul_right p1.pos h2)).symm
  · intro T' io' y' C' e' ho'
    have hc := GlobalTheory.T.harmonicValuationLowerBound_hostField_all_places D T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c hnab.1 T' io' y' C' e' ho'.1 (wtA w) w.n
      (WeightAlgebra.DF w) (ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTies1.DF_wtA_le (T.Q.Dw j) w)
    convert hc using 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := ho'.2 (p : T.Q.c.F)
    rw [map_natCast] at h1
    have he : (e' : ℝ) ≠ 0 := by exact_mod_cast ho'.1.ne'
    rw [h1]
    push_cast
    rw [mul_div_cancel_left₀ _ he]
end GlobalTheory.ThetaBound
