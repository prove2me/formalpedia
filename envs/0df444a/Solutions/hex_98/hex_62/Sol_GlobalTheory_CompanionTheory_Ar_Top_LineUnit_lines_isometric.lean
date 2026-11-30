-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.LineUnit.lines_isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:07.00113+00:00
-- url     : https://prove2.me/submissions/0f4fc2f6-b664-49a4-94f6-26b8a69e3d4a

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_5b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonTwo
import Theorems.hex_a9.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_pull_mem_mcPts
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_X_mem_mCoordIdeal_iff
import Theorems.hex_0b.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_block_onto
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_pullDeg_single
import Theorems.hex_73.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_exists_unit
import Theorems.hex_a6.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_exists_prop
import Theorems.hex_d0.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_hf_smul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.LineUnit
namespace GlobalTheory.CompanionTheory.Ar.Top.LineUnit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S₀ S : Finset ℕ) (M₀ M₁ : RootModel (CMType H) (D.p + D.q)) (Sys : PB.AnSys (dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (o₀ : RootOrigin Y S₀ M₀ Fx) (o₁ : RootOrigin Y S M₁ Fx) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (κ₀ : M₀.K → K) (v₀ : (Σ k, M₀.ι k) → Σ k, J k) (κ₁ : M₁.K → K) (v₁ : (Σ k, M₁.ι k) → Σ k, J k) (i₀ : M₀.Ω →+* Ω) (i₁ : M₁.Ω →+* Ω) (h₀ : IsBlockMap κ₀ v₀) (h₁ : IsBlockMap κ₁ v₁), (∀ p, y (v₀ p) = i₀ (M₀.y p)) → (∀ p, y (v₁ p) = i₁ (M₁.y p)) → i₀.comp o₀.g = i₁.comp o₁.g → IsArithVar (mCoordIdeal y) (dimFl (CMType H) (D.p + D.q) + 1) → ∃ T : LocPair J ℤ Unit, T.x () = (pullHerm h₀ M₀.A).a ∧ T.x' () = (pullHerm h₁ M₁.A).a ∧ T.IsVertOff (mCoordIdeal y) ∅ ∧ T.IsIsometric (mCoordIdeal y) (fun _ => pullHerm h₀ M₀.A) (fun _ => pullHerm h₁ M₁.A) := by
  intro E _ _ _ H D l Xo c Y S₀ S M₀ M₁ Sys Fx o₀ o₁ Ω _ K _ _ J _ y κ₀ v₀ κ₁ v₁ i₀ i₁ h₀ h₁ hy₀ hy₁ hg ha
  let w₀ : Fin (Fx.m + 1) → Σ k, J k := fun i => v₀ ⟨o₀.k₀, o₀.ix i⟩
  let w₁ : Fin (Fx.m + 1) → Σ k, J k := fun i => v₁ ⟨o₁.k₀, o₁.ix i⟩
  have b₀ : ∀ i, (w₀ i).1 = κ₀ o₀.k₀ := fun i => h₀.2.2.1 _
  have b₁ : ∀ i, (w₁ i).1 = κ₁ o₁.k₀ := fun i => h₁.2.2.1 _
  have s₀ : ∀ q : Σ k, J k, q.1 = κ₀ o₀.k₀ → ∃ i, w₀ i = q := block_onto h₀ o₀.k₀ o₀.ix
  have s₁ : ∀ q : Σ k, J k, q.1 = κ₁ o₁.k₀ → ∃ i, w₁ i = q := block_onto h₁ o₁.k₀ o₁.ix
  have hw : ∀ i, y (w₀ i) = y (w₁ i) := fun i => by
    have e := congrArg (fun φ => φ (Fx.yf i)) hg
    simp only [RingHom.comp_apply] at e
    show y (v₀ _) = y (v₁ _)
    rw [hy₀, hy₁, o₀.y_eq, o₁.y_eq]
    exact e
  obtain ⟨j, hj⟩ := ha.2.1.2.2 (κ₀ o₀.k₀)
  obtain ⟨a, ha'⟩ := s₀ ⟨κ₀ o₀.k₀, j⟩ rfl
  rw [← ha'] at hj
  have hf : (X (w₀ a) : MRing J) ∉ mCoordIdeal y := hj
  have hg' : (X (w₁ a) : MRing J) ∉ mCoordIdeal y := by
    rw [X_mem_mCoordIdeal_iff, ← hw, ← X_mem_mCoordIdeal_iff]
    exact hf
  have d₀ : (pullHerm h₀ M₀.A).a = fun k => (((Pi.single (κ₀ o₀.k₀) 1 : K → ℕ) k : ℕ) : ℤ) :=
    pullDeg_single h₀.1 o₀.A_deg.1 o₀.A_deg.2
  have d₁ : (pullHerm h₁ M₁.A).a = fun k => (((Pi.single (κ₁ o₁.k₀) 1 : K → ℕ) k : ℕ) : ℤ) :=
    pullDeg_single h₁.1 o₁.A_deg.1 o₁.A_deg.2
  have hX : ∀ (q : Σ k, J k) (k : K), q.1 = k →
      GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (X q : MRing J) (Pi.single k 1) := by
    rintro q k rfl
    exact isWeightedHomogeneous_X ℤ (GroundTheory.Heights₂.Heights.NumbersDVR.blockWeight J) q
  refine ⟨⟨fun _ => (pullHerm h₀ M₀.A).a, fun _ => (pullHerm h₁ M₁.A).a,
    fun _ => X (w₀ a), fun _ => X (w₁ a)⟩, rfl, rfl, fun _ => ⟨?_, hf, hg', ?_⟩, fun _ => ⟨rfl, rfl, ?_⟩⟩
  · refine ⟨Pi.single (κ₀ o₀.k₀) 1, Pi.single (κ₁ o₁.k₀) 1, hX _ _ (b₀ a), hX _ _ (b₁ a), ?_⟩
    show _ = (pullHerm h₀ M₀.A).a - (pullHerm h₁ M₁.A).a
    rw [d₀, d₁]
    rfl
  · intro W hW hPW hrel _
    exact exists_unit b₀ b₁ s₀ s₁ hw a hW hPW hrel
  · intro z hz
    obtain ⟨r, hr, hp⟩ := exists_prop b₀ b₁ s₀ s₁ hw hz
    have z₀ := pull_mem_mcPts i₀ h₀ hy₀ hz
    have z₁ := pull_mem_mcPts i₁ h₁ hy₁ hz
    have e₀ := o₀.A_h _ z₀
    have e₁ := o₁.A_h _ z₁
    have es := hf_smul o₁ z₁ hr
    have hfun : (fun i => z (w₀ i)) = fun i => r * z (w₁ i) := funext hp
    show ‖eval z (map (Int.castRingHom ℂ) (X (w₀ a)))‖ * M₁.A.h (fun p => z (v₁ p)) =
      ‖eval z (map (Int.castRingHom ℂ) (X (w₁ a)))‖ * M₀.A.h (fun p => z (v₀ p))
    rw [map_X, map_X, eval_X, eval_X, e₀, e₁]
    have e₂ : Fx.hf (fun i => z (v₀ ⟨o₀.k₀, o₀.ix i⟩)) = ‖r‖ * Fx.hf (fun i => z (v₁ ⟨o₁.k₀, o₁.ix i⟩)) := by
      rw [← es]
      exact congrArg Fx.hf hfun
    rw [e₂, hp a, norm_mul]
    ring
end GlobalTheory.CompanionTheory.Ar.Top.LineUnit
