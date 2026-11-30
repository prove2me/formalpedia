-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.on_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:33.983573+00:00
-- url     : https://prove2.me/submissions/5ed8e2cc-5267-44a3-bf6e-fa1ee04018e0

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Definitions.hex_75.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBound
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_a2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SandwichPointOverFieldExtStatement
import Definitions.hex_27.hex_31.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelGeo
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Theorems.hex_b1.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_val_smul
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_unique
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_valAt_base
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_c4.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_eigSp_of_mem_htDual
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b4.hex_14.Thm_GlobalTheory_T_sandwich_point_over_field_ext
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
import Theorems.hex_a7.hex_4e.Thm_PositivityTheory_HtPt_Gh_unitAt_centre_iff
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y) {R : Type} [CommRing R] [IsLocalRing R] (z : Sp R ⟶ 𝔐.X)
variable {C : Type} [Field C] [CharZero C] [Algebra R C] {EC : Type} [AddCommGroup EC] [Module C EC] [Module R EC]
  [IsScalarTower R C EC] (MC : LieModel 𝔐.t.G (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) EC)
  (ρC : 𝓞 E →+* Module.End C EC) (hact : MC.IsActOf 𝔐.t.act.act ρC)
include hact
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution {p : ℕ} (hpS : p ∈ S) (κ : Ω) (hfree : HT.HTFree 𝔐 p) (hsand : HT.Sandwich 𝔐 p κ)
    (v : Valuation C NNReal) (hv : v.Integers R) (hvp : v (p : C) < 1) (s : CMType H ⊕ CMType H)
    (σ : 𝓞 E →+* R) (hσ : ∀ a, ValAt 𝔐.ξ z (𝔐.emb s a) (σ a)) (κz : R) (hκ : ValAt 𝔐.ξ z κ κz) :
    𝔐.M.fibAt 𝔐.M.lat z MC ⊓ (eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R ≤ 𝔐.M.fibAt (𝔐.V s) z MC ∧
    ∀ w ∈ 𝔐.M.fibAt (𝔐.V s) z MC, ∀ d ∈ differentIdeal ℤ (𝓞 E), κz • σ d • w ∈
      𝔐.M.fibAt 𝔐.M.lat z MC ⊓ (eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R := by
  have hξ := 𝔐.tie.gen
  have hp : p.Prime := 𝔐.S_prime p hpS
  haveI : Fact p.Prime := ⟨hp⟩
  have h : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  obtain ⟨h1, h2, -⟩ := GlobalTheory.T.sandwich_point_over_field_ext E H D l Xo c _ _ Y S Ω K J y 𝔐 p hpS κ hfree hsand C v R hv hvp z EC MC ρC s σ κz
    hact hσ hκ
  have hpu : ¬ IsUnit (p : R) := fun hu => by
    have := hv.one_of_isUnit hu
    rw [map_natCast] at this
    exact hvp.ne this
  have hq : InFibre 𝔐.ξ p ⟨centre z, h⟩ := fun hu => hpu ((PositivityTheory.HtPt.Gh.unitAt_centre_iff hξ z h p).1 hu)
  have hu : ∀ p' ∈ S, InFibre 𝔐.ξ p' ⟨centre z, h⟩ → p' = p := by
    intro p' hp' hf
    by_contra hne
    have hc : IsCoprime (p' : R) (p : R) :=
      Nat.Coprime.cast ((Nat.coprime_primes (𝔐.S_prime p' hp') hp).2 hne)
    obtain ⟨a, b, hab⟩ := hc
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h1 | h1
    · exact hf ((PositivityTheory.HtPt.Gh.unitAt_centre_iff hξ z h p').2 (isUnit_of_mul_isUnit_right h1))
    · exact hpu (isUnit_of_mul_isUnit_right h1)
  have hV : 𝔐.V s ⟨centre z, h⟩ = 𝔐.HT p s ⟨centre z, h⟩ := Lat.patch_of_unique _ _ _ hpS hq hu
  have hreg : ∀ a, 𝔐.emb s a ∈ regAt 𝔐.ξ ⟨centre z, h⟩ := fun a => by
    obtain ⟨_, t, ht, -⟩ := hσ a
    exact ⟨t, ht⟩
  have hA : ∀ e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) ⟨centre z, h⟩, e ∈ 𝔐.V s ⟨centre z, h⟩ := by
    intro e he
    rw [hV]
    cases s with
    | inr τ => exact he
    | inl τ =>
      exact Submodule.subset_span ⟨𝔐.M.mem_eigSp_of_mem_htDual _ _ _ _ he, fun d _ =>
        Submodule.smul_mem _ (⟨_, hreg d⟩ : regAt 𝔐.ξ ⟨centre z, h⟩) he⟩
  have hB : ∀ d ∈ differentIdeal ℤ (𝓞 E), ∀ e ∈ 𝔐.V s ⟨centre z, h⟩,
      𝔐.emb s d • e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) ⟨centre z, h⟩ := by
    intro d hd e he
    rw [hV] at he
    cases s with
    | inr τ => exact Submodule.smul_mem _ (⟨_, hreg d⟩ : regAt 𝔐.ξ ⟨centre z, h⟩) he
    | inl τ =>
      induction he using Submodule.span_induction with
      | mem x hx => exact hx.2 d hd
      | zero => rw [smul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | smul a x _ hx =>
        have e1 : 𝔐.emb (.inl τ) d • a • x = a • 𝔐.emb (.inl τ) d • x := smul_comm (𝔐.emb (.inl τ) d) (a : Ω) x
        rw [e1]
        exact Submodule.smul_mem _ a hx
  refine ⟨h1.trans (Submodule.span_mono fun x ⟨h1, e, h2, h3⟩ => ⟨h1, e, hA e h2, h3⟩), fun w hw d hd => h2 _ ?_⟩
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, e, h2, h3⟩ := hx
    refine Submodule.subset_span ⟨h, _, hB d hd e h2, ?_⟩
    have := PtHt.FinFrame.val_smul (LieTangent.valAt_base hξ (algebraMap R C) (hσ d)) h3
    rwa [algebraMap_smul] at this
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
end LevelTowerAlt.LocalPrimeBound
