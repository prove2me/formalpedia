-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.leadE_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:52.868427+00:00
-- url     : https://prove2.me/submissions/3f1bcf04-260e-478a-ab5a-9865acfee775

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_45.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexLeadSurjective
import Theorems.hex_dc.hex_2a.Thm_GlobalTheory_CompanionTheory_CechSerre_extend_step
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_1c.hex_c3.Thm_GlobalTheory_CompanionTheory_CechSerre_leadE_eq
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution {R : Type} [CommRing R] (K : DCx.{w} R) (a j : ℕ)
    (hac : ∀ p q, q < a → Subsingleton ((K.col p).H q)) :
    Function.Surjective (leadE K j a (n := a + j)) := by
  intro t
  obtain ⟨c, hc, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (colH K a) j).1 t
  obtain ⟨y, hy, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (K.col j) a).1 c
  have hcls : ∀ (C : CrystallineSemistableComparison.Cx R) (m : ℕ) (u v : C.X m) (hu : C.d m u = 0) (hv : C.d m v = 0),
      u = v → C.cls u hu = C.cls v hv := by
    rintro C m u v hu hv rfl
    rfl
  have hy' : K.dv j a y = 0 := hy
  have hdh : K.dh j a y ∈ (K.col (j + 1)).B a := by
    have hb : (K.col (j + 1)).d a ((colMap K j).f a y) = 0 := by
      show K.dv (j + 1) a (K.dh j a y) = 0
      rw [← K.hv j a y, hy', map_zero]
    have h1 : (colMap K j).mapH a ((K.col j).cls y hy) = 0 := hc
    rw [CrystallineSemistableComparison.P.mapH_cls (colMap K j) a y hy hb] at h1
    exact ((CrystallineSemistableComparison.P.cls_surj (K.col (j + 1)) a).2.1 _ hb).mp h1
  have hmemT : ∀ (m : ℕ) (u : ∀ p q, K.X p q), u ∈ K.T m ↔ ∀ p q, p + q ≠ m → u p q = 0 :=
    fun _ _ => Iff.rfl
  have hx0 : K.sgl j a y ∈ K.T (a + j) := (hmemT _ _).2 fun p q hpq => K.sgl_ne y (by omega)
  have hDx0 : ∀ p r, p < j + 1 → K.D (K.sgl j a y) p r = 0 := by
    intro p r hp
    rw [CrystallineSemistableComparison.DCx.D_sgl, hy', map_zero, smul_zero, add_zero, K.sgl_ne _ (Or.inl (by omega))]
  have hstep : ∀ k : ℕ, ∃ x ∈ K.T (a + j), (∀ p r, p < j + 1 → x p r = K.sgl j a y p r) ∧
      ∀ p r, p < j + 2 + k → K.D x p r = 0 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x', hx', hag, hD'⟩ := extend_step K (a + j) (j + 1) (K.sgl j a y) hx0 hDx0 (by
        intro q hq
        obtain rfl : q = a := by omega
        rw [CrystallineSemistableComparison.DCx.D_sgl, hy', map_zero, smul_zero, add_zero, K.sgl_self]
        exact hdh)
      exact ⟨x', hx', hag, fun p r hp => hD' p r (by omega)⟩
    | succ k ih =>
      obtain ⟨x, hx, hag, hD⟩ := ih
      obtain ⟨x', hx', hag', hD'⟩ := extend_step K (a + j) (j + 2 + k) x hx hD (by
        intro q hq
        have hqa : q < a := by omega
        have hdv : (K.col (j + 2 + k)).d q (K.D x (j + 2 + k) q) = 0 :=
          dv_lead K (K.D x) (K.DD x) (j + 2 + k) q hD
        have := hac (j + 2 + k) q hqa
        exact ((CrystallineSemistableComparison.P.cls_surj (K.col (j + 2 + k)) q).2.1 _ hdv).mp (Subsingleton.elim _ _))
      exact ⟨x', hx', fun p r hp => (hag' p r (by omega)).trans (hag p r hp),
        fun p r hp => hD' p r (by omega)⟩
  obtain ⟨x, hx, hag, hD⟩ := hstep a
  have hD0 : K.D x = 0 := by
    funext p r
    by_cases hp : p < j + 2 + a
    · exact hD p r hp
    · exact (hmemT _ _).1 (K.D_mem _ x hx) p r (by omega)
  have hZ : (⟨x, hx⟩ : K.T (a + j)) ∈ K.tot.Z (a + j) := LinearMap.mem_ker.2 (Subtype.ext hD0)
  have hxy : x j a = y := (hag j a (by omega)).trans (K.sgl_self j a y)
  have hzf : (⟨⟨x, hx⟩, hZ⟩ : K.tot.Z (a + j)) ∈ Zf K (a + j) j := by
    intro p q hp
    exact (hag p q (by omega)).trans (K.sgl_ne y (Or.inl (by omega)))
  refine ⟨⟨⟨⟨x, hx⟩, hZ⟩, hzf⟩, ?_⟩
  rw [leadE_eq]
  apply hcls
  rw [leadC_eq K j a _ (by show (K.col j).d a (x j a) = 0; rw [hxy]; exact hy)]
  exact hcls _ _ _ _ _ _ hxy
end GlobalTheory.CompanionTheory.CechSerre
