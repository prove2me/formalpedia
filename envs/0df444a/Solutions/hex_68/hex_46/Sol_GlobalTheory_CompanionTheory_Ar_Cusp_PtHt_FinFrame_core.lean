-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:29:40.01698+00:00
-- url     : https://prove2.me/submissions/505a7036-73df-4cfd-8ee7-e93db1840fa6

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Theorems.hex_b4.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_frame_compare
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_exists_bot_point
import Theorems.hex_3f.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_centre_specializes
import Theorems.hex_99.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_prime_cases
import Theorems.hex_1f.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_bad_finite
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_exists_smul_mem_iff
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_val_sum
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_local_iff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
variable {L : Type} [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
theorem _root_.solution (hξ : IsCptGen ξ) (all : ∀ q : X, genPt ξ ⤳ q) (z : Sp (𝓞 L) ⟶ X) (M : LieModel G ξ Li)
    (ML : LieModel G (spMap (algebraMap (𝓞 L) L) ≫ z) V) (Vl : Lat ξ Li) {m : ℕ} (U : Submodule Ω Li)
    (s : Fin m → Li) (sL : Fin m → V) (hvb : Vl.IsVB m U)
    (hs : Vl.IsFrameAt s ⟨centre (spMap (algebraMap (𝓞 L) L) ≫ z), all _⟩)
    (hval : ∀ k, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) (s k) (ML.pt (sL k))) :
    ∃ (T : FinitePlace L → Matrix (Fin m) (Fin m) L) (T' : FinitePlace L → Matrix (Fin m) (Fin m) Ω)
      (b' : FinitePlace L → Fin m → Li),
      (∀ v, Vl.IsFrameAt (b' v) ⟨z (primeOf v), all _⟩) ∧ (∀ v k, b' v k = ∑ k', T' v k' k • s k') ∧
      (∀ v i j, ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (T' v i j) (T v i j)) ∧ (∀ v, (T v).det ≠ 0) ∧
      {v : FinitePlace L | ¬ ((∀ i j, v (T v i j) ≤ 1) ∧ v (T v).det = 1)}.Finite ∧
      ∀ x, x ∈ (⨅ 𝔭 : PrimeSpectrum (𝓞 L), Submodule.span (𝓞 L) {x | ∃ s ∉ 𝔭.asIdeal, s • x ∈ Submodule.span (𝓞 L)
          {x' | ∃ e ∈ Vl ⟨z 𝔭, all _⟩, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')}}) ↔
        x ∈ Submodule.span L (Set.range sL) ∧ ∀ v : FinitePlace L, ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧
          t • x ∈ Submodule.span (𝓞 L) (Set.range fun k => ∑ j, T v j k • sL j) := by
  classical
  have hp : ∀ 𝔭 : PrimeSpectrum (𝓞 L), ∃ (W : X.Opens) (b : Fin m → Li), z 𝔭 ∈ W ∧
      ∀ q : Cpt ξ, q.1 ∈ W → Vl.IsFrameAt b q := fun 𝔭 => by
    obtain ⟨W, hW, b, -, hb⟩ := hvb ⟨z 𝔭, all _⟩ trivial
    exact ⟨W, b, hW, fun q hq => hb q trivial hq⟩
  choose W b hW hb using hp
  have hcen : ∀ 𝔭, centre (spMap (algebraMap (𝓞 L) L) ≫ z) ∈ W 𝔭 := fun 𝔭 =>
    (centre_specializes z 𝔭).mem_open (W 𝔭).isOpen (hW 𝔭)
  have hcmp := fun 𝔭 => frame_compare hξ (spMap (algebraMap (𝓞 L) L) ≫ z) (all _) Vl hs (hb 𝔭 _ (hcen 𝔭))
  choose T' T hT hTv hdet using hcmp
  obtain ⟨t, ht⟩ := (isCompact_univ (X := PrimeSpectrum (𝓞 L))).elim_finite_subcover
    (fun 𝔭 : PrimeSpectrum (𝓞 L) => z ⁻¹' ((W 𝔭 : X.Opens) : Set X))
    (fun 𝔭 => (W 𝔭).isOpen.preimage z.continuous)
    (fun 𝔭 _ => Set.mem_iUnion.2 ⟨𝔭, hW 𝔭⟩)
  have hcov : ∀ v : FinitePlace L, ∃ 𝔭 ∈ t, z (primeOf v) ∈ W 𝔭 := fun v => by
    have := ht (Set.mem_univ (primeOf v))
    simp only [Set.mem_iUnion] at this
    obtain ⟨𝔭, h𝔭, h⟩ := this
    exact ⟨𝔭, h𝔭, h⟩
  choose i hi hiv using hcov
  have hfr : ∀ v, Vl.IsFrameAt (b (i v)) ⟨z (primeOf v), all _⟩ := fun v => hb _ _ (hiv v)
  have hrel : ∀ v k, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) (b (i v) k)
      (ML.pt (∑ j, T (i v) j k • sL j)) := fun v k => by
    rw [hT (i v) k]
    exact val_sum (all _) (fun j => hTv (i v) j k) hval
  refine ⟨fun v => T (i v), fun v => T' (i v), fun v => b (i v), hfr, fun v k => hT _ k, fun v a c => hTv _ a c,
    fun v => hdet _, ?_, fun x => ?_⟩
  · refine (Set.Finite.biUnion t.finite_toSet fun 𝔭 _ => bad_finite (T 𝔭) (hdet 𝔭)).subset fun v hv => ?_
    exact Set.mem_biUnion (hi v) hv
  · obtain ⟨o₀, h0, h1⟩ := exists_bot_point z
    have hs' : Vl.IsFrameAt s ⟨z o₀, all _⟩ := by
      have e : (⟨z o₀, all _⟩ : Cpt ξ) = ⟨centre (spMap (algebraMap (𝓞 L) L) ≫ z), all _⟩ := Subtype.ext h1
      rw [e]
      exact hs
    have hbot := local_iff hξ all z M ML Vl o₀ hs' hval x
    have hloc := fun v => local_iff hξ all z M ML Vl (primeOf v) (hfr v) (hrel v) x
    rw [Submodule.mem_iInf]
    constructor
    · intro h
      refine ⟨?_, fun v => ?_⟩
      · obtain ⟨c, hc, hx⟩ := hbot.1 (h o₀)
        refine (exists_smul_mem_iff sL x).1 ⟨c, fun e => hc ?_, hx⟩
        rw [h0, e]
        exact Ideal.zero_mem _
      · obtain ⟨c, hc, hx⟩ := (hloc v).1 (h (primeOf v))
        exact ⟨c, hc, hx⟩
    · rintro ⟨hx, hv⟩ 𝔭
      rcases prime_cases 𝔭 with h𝔭 | ⟨v, rfl⟩
      · obtain rfl : 𝔭 = o₀ := PrimeSpectrum.ext (h𝔭.trans h0.symm)
        obtain ⟨c, hc, hcx⟩ := (exists_smul_mem_iff sL x).2 hx
        refine hbot.2 ⟨c, fun e => hc ?_, hcx⟩
        rw [h0] at e
        exact e
      · obtain ⟨c, hc, hcx⟩ := hv v
        exact (hloc v).2 ⟨c, hc, hcx⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
