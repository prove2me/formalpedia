-- Prove2me | solution 1 for PositivityTheory.Xgn.t_plucker_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:46.444396+00:00
-- url     : https://prove2.me/submissions/0e5022f5-1cec-4230-bec7-e6df0687fe48

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_97.hex_a5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPluckerFrame
import Theorems.hex_d6.hex_c6.Thm_PositivityTheory_Xgn_A_plucker_frame_genDual_span
import Theorems.hex_3d.hex_0e.Thm_PositivityTheory_Xgn_A_plucker_frame_flagMinor_smul
import Theorems.hex_70.hex_fe.Thm_PositivityTheory_Xgn_A_plucker_frame_ne_zero_of_mseg
import Theorems.hex_79.hex_73.Thm_PositivityTheory_Xgn_A_plucker_frame_ratio_mem
import Theorems.hex_84.hex_b3.Thm_PositivityTheory_Xgn_A_plucker_frame_prod_zpow_sub
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family
import Theorems.hex_93.hex_34.Thm_PositivityTheory_Xgn_t_minor_graded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (J : Type) [Fintype J] [DecidableEq J] (E : J → ChartBundle O (mseg x) N V) (M : J → ℕ) (a : J → K → ℤ) (φ : ∀ j, Fin (M j) → Module.Dual Ω V), (∀ j, IsTwistedDualGens x (E j) (a j) (φ j)) → ∀ (w : Module.Basis (Fin N) Ω V) (j : J) (EB : ChartBundle O (mseg (joinCoord x (pluckerCoord φ w))) N V), IsPull O x (pluckerCoord φ w) (E j) EB → IsFlagFrame (joinCoord x (pluckerCoord φ w)) EB w (pluckerDeg (a j) j) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x N V _ _ J _ _ E M a φ hE w j EB hpull
  letI hfin : ∀ k, Fintype (Sum.elim ι (pluckerIdx N M) k) := fun k =>
    match k with
    | Sum.inl k => inferInstanceAs (Fintype (ι k))
    | Sum.inr k => inferInstanceAs (Fintype (Fin (k.2 : ℕ) → Fin (M k.1)))
  refine ⟨fun c hc i => ?_⟩
  have hc' : mseg (joinCoord x (pluckerCoord φ w)) c ≠ 0 := hc
  set c0 : ∀ k, ι k := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.restrictChart c with hc0def
  have hx0 : ∀ k, x ⟨k, c0 k⟩ ≠ 0 := fun k => PositivityTheory.Xgn.A_plucker_frame.ne_zero_of_mseg (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inl k)
  have hz0 : ∀ p : J × Fin (N + 1), (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr p, c (Sum.inr p)⟩ ≠ 0 :=
    fun p => PositivityTheory.Xgn.A_plucker_frame.ne_zero_of_mseg (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inr p)
  have hc0 : mseg x c0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hx0 k
  have hle : ∀ r ∈ chartRing O (mseg x) c0, r ∈ chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c := by
    intro r hr
    refine (Algebra.adjoin_le ?_) hr
    rintro _ ⟨t, rfl⟩
    let t' : ∀ k, Sum.elim ι (pluckerIdx N M) k := fun k =>
      Sum.rec (motive := fun k => Sum.elim ι (pluckerIdx N M) k) t (fun p => c (Sum.inr p)) k
    have hZ : ∏ p : J × Fin (N + 1), (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr p, c (Sum.inr p)⟩ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => hz0 p
    have heq : mseg (joinCoord x (pluckerCoord φ w)) t' / mseg (joinCoord x (pluckerCoord φ w)) c = mseg x t / mseg x c0 := by
      unfold mseg
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      show ((∏ k, x ⟨k, t k⟩) * ∏ p : J × Fin (N + 1), (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr p, c (Sum.inr p)⟩) /
        ((∏ k, x ⟨k, c0 k⟩) * ∏ p : J × Fin (N + 1), (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr p, c (Sum.inr p)⟩) = _
      rw [mul_div_mul_right _ _ hZ]
    show mseg x t / mseg x c0 ∈ _
    rw [← heq]
    exact Algebra.subset_adjoin ⟨t', rfl⟩
  have hL0 : LocFree (chartRing O (mseg x) c0) N ((E j).lat c0) :=
    ((t_bundle_of_family O Ω K ι x N V).2 (E j)).2 c0 hc0
  have hL : LocFree (chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c) N (EB.lat c) :=
    ((t_bundle_of_family O Ω (K ⊕ (J × Fin (N + 1))) (Sum.elim ι (pluckerIdx N M)) (joinCoord x (pluckerCoord φ w)) N V).2 EB).2 c hc'
  set t : Ω := ∏ k, x ⟨k, c0 k⟩ ^ (-(a j k)) with ht
  set P : Ω := ∏ k, x ⟨k, c0 k⟩ ^ (a j k) with hP
  have htP : t * P = 1 := by
    rw [ht, hP, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hx0 k))]
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one htP
  have hgd0 : GenDual (chartRing O (mseg x) c0) ((E j).lat c0) (fun l => t • φ j l) := by
    refine ⟨fun l v hv => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨r, hr, hrv⟩ := (hE j).sections c0 hc0 l v hv
      rw [LinearMap.smul_apply, hrv, smul_eq_mul]
      show t * (r * P) ∈ _
      rw [mul_left_comm, htP, mul_one]
      exact hr
    · obtain ⟨u, hu, hψeq⟩ := (hE j).generate c0 hc0 ψ hψ
      refine ⟨u, hu, ?_⟩
      rw [hψeq]
      refine Finset.sum_congr rfl fun l _ => ?_
      show _ = u l • t • φ j l
      rw [smul_smul]
  have hgd : GenDual (chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c) (EB.lat c) (fun l => t • φ j l) := by
    rw [hpull c hc']
    exact PositivityTheory.Xgn.A_plucker_frame.genDual_span (chartRing O (mseg x) c0) (chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c) hle ((E j).lat c0) hL0 _ hgd0
  have hsm : ∀ (n : ℕ) (hn : n ≤ N) (I : Fin n → Fin (M j)),
      flagMinor (fun l => t • φ j l) w n hn I = t ^ n * flagMinor (φ j) w n hn I :=
    fun n hn I => PositivityTheory.Xgn.A_plucker_frame.flagMinor_smul (φ j) w t n hn I
  have hI := PositivityTheory.Xgn.A_plucker_frame.ne_zero_of_mseg (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inr (j, i.castSucc))
  have hJ := PositivityTheory.Xgn.A_plucker_frame.ne_zero_of_mseg (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inr (j, i.succ))
  have key := t_minor_graded (chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c) N (M j) (EB.lat c) hL (fun l => t • φ j l) hgd w i
    (c (Sum.inr (j, i.castSucc)) : Fin (i : ℕ) → Fin (M j))
    (c (Sum.inr (j, i.succ)) : Fin ((i : ℕ) + 1) → Fin (M j))
    (by
      rw [hsm (i : ℕ) _ (c (Sum.inr (j, i.castSucc)))]
      exact mul_ne_zero (pow_ne_zero _ ht0) hI)
    (fun I' => by
      rw [hsm _ _ I', hsm (i : ℕ) _ (c (Sum.inr (j, i.castSucc))), mul_div_mul_left _ _ (pow_ne_zero _ ht0)]
      exact PositivityTheory.Xgn.A_plucker_frame.ratio_mem (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inr (j, i.castSucc)) I')
    (by
      rw [hsm ((i : ℕ) + 1) _ (c (Sum.inr (j, i.succ)))]
      exact mul_ne_zero (pow_ne_zero _ ht0) hJ)
    (fun J' => by
      rw [hsm _ _ J', hsm ((i : ℕ) + 1) _ (c (Sum.inr (j, i.succ))), mul_div_mul_left _ _ (pow_ne_zero _ ht0)]
      exact PositivityTheory.Xgn.A_plucker_frame.ratio_mem (joinCoord x (pluckerCoord φ w)) c hc' (Sum.inr (j, i.succ)) J')
  rw [key]
  unfold degLat
  have hQ : ∀ {A B : Ω}, A = B → ({s : Ω | ∃ r ∈ chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c, s = r * A} =
      {s : Ω | ∃ r ∈ chartRing O (mseg (joinCoord x (pluckerCoord φ w))) c, s = r * B}) := fun h => by rw [h]
  apply hQ
  rw [hsm (i : ℕ) _ (c (Sum.inr (j, i.castSucc))), hsm ((i : ℕ) + 1) _ (c (Sum.inr (j, i.succ))), Fintype.prod_sum_type]
  simp only [pluckerDeg, Sum.elim_inl, Sum.elim_inr]
  rw [PositivityTheory.Xgn.A_plucker_frame.prod_zpow_sub (fun p => (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr p, c (Sum.inr p)⟩) hz0]
  have hPt : P = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact htP)
  show t ^ (i : ℕ) * (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr (j, i.castSucc), c (Sum.inr (j, i.castSucc))⟩ /
      (t ^ ((i : ℕ) + 1) * (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr (j, i.succ), c (Sum.inr (j, i.succ))⟩) =
    P * ((joinCoord x (pluckerCoord φ w)) ⟨Sum.inr (j, i.castSucc), c (Sum.inr (j, i.castSucc))⟩ /
      (joinCoord x (pluckerCoord φ w)) ⟨Sum.inr (j, i.succ), c (Sum.inr (j, i.succ))⟩)
  rw [hPt, pow_succ]
  field_simp
end PositivityTheory.Xgn
