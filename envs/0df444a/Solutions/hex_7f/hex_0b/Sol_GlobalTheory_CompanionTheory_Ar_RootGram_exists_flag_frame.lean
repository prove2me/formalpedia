-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootGram.exists_flag_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:31.370277+00:00
-- url     : https://prove2.me/submissions/700e798a-56a3-4593-b5ee-95dbb37a07e7

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Definitions.hex_ca.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormulaStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
import Theorems.hex_a0.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootGram__Multi_eq_prod_smul_2d39705486c0
import Theorems.hex_25.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_diag_ne_zero
import Theorems.hex_9c.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_exists_gram
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_sub_mem_flagStep
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootGram
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.RootGram
theorem _root_.solution [NumberField c.F] {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {𝔐 : HodgeCpt Y S y} (Fl : 𝔐.Flag)
    {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} (hz : 𝔐.Interior z) (s : CMType H ⊕ CMType H) :
    ∃ (b : Fin (labelRk D s) → 𝔐.Li) (Γ : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) ℂ)
      (t : Fin (labelRk D s) → Ω), (𝔐.V s).IsFrameAt b ⟨centre z, 𝔐.all _⟩ ∧ 𝔐.M.GramAt 𝔐.t.PP.L z b Γ ∧ Γ.PosDef ∧
      (∀ k, t k ≠ 0) ∧ exteriorPower.ιMulti Ω _ b = (∏ k, t k) • exteriorPower.ιMulti Ω _ (Fl.b s) ∧
      ∀ k, 𝔐.M.IsGrNorm 𝔐.t.PP.L (𝔐.V s) (Fl.b s) k z (t k)
        (Real.sqrt (leadMinor Γ ((k : ℕ) + 1) / leadMinor Γ k)) := by
  obtain ⟨U, hU, b, hflag, hb⟩ := Fl.sub s ⟨centre z, 𝔐.all _⟩ trivial
  have hfr := hb ⟨centre z, 𝔐.all _⟩ trivial hU
  obtain ⟨Γ, hΓ, hP⟩ := exists_gram 𝔐 hz s hfr
  have ht : ∀ k : Fin (labelRk D s), ∃ a : Ω, b k - a • Fl.b s k ∈ flagStep Ω (Fl.b s) k := fun k =>
    GrNorm.exists_sub_mem_flagStep k (hflag _ ▸ Submodule.subset_span ⟨k, Nat.lt_succ_self _, rfl⟩)
  choose t ht using ht
  exact ⟨b, Γ, t, hfr, hΓ, hP, fun k => diag_ne_zero hfr.1 hflag k (ht k), ιMulti_eq_prod_smul ht,
    fun k => ⟨𝔐.all _, b, Γ, hflag, hfr, ht k, hΓ, hP, rfl⟩⟩
end GlobalTheory.CompanionTheory.Ar.RootGram
