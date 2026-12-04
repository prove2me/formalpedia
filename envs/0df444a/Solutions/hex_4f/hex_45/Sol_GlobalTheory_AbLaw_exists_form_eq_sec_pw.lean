-- Prove2me | solution 1 for GlobalTheory.AbLaw.exists_form_eq_sec_pw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:20:14.492169+00:00
-- url     : https://prove2.me/submissions/7ba2874a-d389-41d4-856f-57ce34db440c

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Theorems.hex_91.hex_c7.Thm_GlobalTheory_exists_X_pow_smul_mem_span_of_dehomogenisation
import Theorems.hex_0f.hex_ed.Thm_GlobalTheory_AbLaw_grSum_eq_zero_of_X_pow_smul
import Theorems.hex_b0.hex_ad.Thm_GlobalTheory_AbLaw_twCoord_twZeroTrivEquiv_one
import Theorems.hex_d7.hex_a8.Thm_GlobalTheory_AbLaw_exists_eq_smul_restrict_one
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_AbLaw_exists_smul_of_twCoord
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_GrSum_of_mem_grading
import Theorems.hex_e2.hex_6b.Thm_GlobalTheory_T_exists_dehomogenisation_twisted_chart
import Theorems.hex_51.hex_ed.Thm_GlobalTheory_mem_span_of_saturating_of_le
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory
open GlobalTheory.AbLaw
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R)) {H : LB Y}
  {m : ℕ} (s : Fin (m + 1) → LB.Sec H) (M : LB Y)
namespace GlobalTheory.AbLaw
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) [IsNoetherianRing R] (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H), H.IsLB → VeryAmpleBy f H s → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ σ : LB.Sec (pw H t), ∃ F : MvPolynomial (Fin (m + 1)) R, F.IsHomogeneous t ∧ ∀ k : H.ι, σ.f k = MvPolynomial.eval₂Hom (cst f (H.U k)) (fun j => (s j).f k) F := by
  intro R _ Y f _ H m s hH hs
  let hx := operatorsCommute_mulSec f s (Inh.trivLB Y)
  let g : GrSum (hx ⊤) := GrSum.of (hx ⊤) 0 (SecOnR.of f _ ⊤ (twZeroTrivEquiv hH ⊤ 1))
  have hg : g ∈ GrSum.grading (hx ⊤) 0 := GrSum.of_mem_grading _ _ _
  obtain ⟨n₀, hn₀⟩ := mem_span_of_saturating_of_le (Fin (m + 1)) R (GrSum (hx ⊤))
    (GrSum.grading (hx ⊤)) 1 (fun _ => 0) (fun _ => g) (fun _ => hg)
    (fun i y => by
      obtain ⟨-, r, hr, hπ⟩ := hs.2 i
      obtain ⟨hi, ε, -, hker, hε⟩ :=
        GlobalTheory.T.exists_dehomogenisation_twisted_chart R Y f H m s _ hH (Inh.trivLB_isLB Y) hs hx i r hr
      exact exists_X_pow_smul_mem_span_of_dehomogenisation (GrSum.grading (hx ⊤)) i hπ
        ((MvPolynomial.eval₂Hom_X' _ _ i).trans hi) ε hker hg
        (fun z => by rw [hε]; exact exists_eq_smul_restrict_one hH _ z) _
        (Submodule.subset_span (Set.mem_range_self (f := fun _ : Fin 1 => g) 0)) y)
    (grSum_eq_zero_of_X_pow_smul f s _ hs.1)
  refine ⟨n₀.toNat, fun t ht σ => ?_⟩
  have hσ := GrSum.of_mem_grading (hx ⊤) t (SecOnR.of f _ ⊤ (twTrivOfSec σ))
  have hm := hn₀ t (by omega) _ hσ
  rw [Set.range_const, LinearMap.span_singleton_eq_range] at hm
  have hgr : IsGradedMap (polyGrading (Fin (m + 1)) R) (GrSum.grading (hx ⊤))
      (LinearMap.toSpanSingleton (MvPolynomial (Fin (m + 1)) R) _ g) := fun n p hp => by
    have := grSMul_mem (GrSum.grading (hx ⊤)) hp hg
    rwa [zero_add] at this
  obtain ⟨F, hF, e⟩ := hgr.exists_mem_of_mem_range hσ hm
  refine ⟨F, mem_polyGrading_natCast.1 hF, fun k => ?_⟩
  obtain ⟨y', hy', hc⟩ := exists_smul_of_twCoord R Y f H m s _ hx ⊤ F t 0 t
    (twZeroTrivEquiv hH ⊤ 1) hF (zero_add _).symm
  have hyy : twTrivOfSec σ = y' := GrSum.of_injective (hx ⊤) t (e.symm.trans hy')
  have h := hc PUnit.unit k
  rw [← hyy, twCoord_twZeroTrivEquiv_one hH ⊤ PUnit.unit k, _root_.mul_one] at h
  have h' := congrArg (rs Y (le_inf le_top (le_inf le_top le_rfl) : H.U k ≤ ⊤ ⊓ (⊤ ⊓ H.U k))) h
  exact ((rs_rs _ _ _).trans (rs_self _ _)).symm.trans (h'.trans ((rs_rs _ _ _).trans (rs_self _ _)))
end GlobalTheory.AbLaw
