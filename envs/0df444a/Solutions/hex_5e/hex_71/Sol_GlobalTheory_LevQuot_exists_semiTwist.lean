-- Prove2me | solution 1 for GlobalTheory.LevQuot.exists_semiTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:01.209146+00:00
-- url     : https://prove2.me/submissions/1b87a83c-879b-495e-b865-fd62f03b1fd3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Theorems.hex_ef.hex_9c.Thm_GlobalTheory_LevQuot_isReduced_moduli
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_24.hex_39.Thm_GlobalTheory_Moduli_LevelAction_eta_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_67.Thm_GlobalTheory_SimAlg_dvd_mult_inv
import Theorems.hex_3e.hex_f1.Thm_GlobalTheory_SimAlg_dvd_mult_tower
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_SimAlg_exists_form_eq_one
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LevQuot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H}
namespace GlobalTheory.LevQuot
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) (Xo : Moduli D l) (σ : KA l →+* KA l) (g : Sim D)
    (hρ : σ (baseKA l).ρ = (baseKA l).ρ) (hζ : σ (baseKA l).ζ = (baseKA l).ζ ^ g.ν l.A)
    (hg : ∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ∃ (f : Xo.X ⟶ Xo.X) (m : SABMap Xo.univ.t Xo.univ.t f), SemiTwist Xo f m.φ (g.f l.A) σ := by
  obtain ⟨a₀, b₀, hab⟩ := GlobalTheory.SimAlg.exists_form_eq_one hpq
  have hν : ∀ n m : ℕ, 0 < n → 0 < m → (n : ℤ) ∣ g.ν (n * m) - g.ν n ∧ IsCoprime (g.ν n) (n : ℤ) := by
    intro n m hn hm
    refine ⟨GlobalTheory.SimAlg.dvd_mult_tower g hn hm hab, ?_⟩
    obtain ⟨h, hh⟩ := g.inv n hn
    obtain ⟨c, hc⟩ := GlobalTheory.SimAlg.dvd_mult_inv g hn hab h (fun x => (hh x).2)
    exact ⟨D.EF (h a₀) (h b₀), -c, by linear_combination hc⟩
  let b' : Base l (KA l) :=
    { unit := (baseKA l).unit
      ρ := (baseKA l).ρ
      ρ_sq := (baseKA l).ρ_sq
      ζ := σ (baseKA l).ζ
      ζ_prim := (baseKA l).ζ_prim.map_of_injective σ.injective }
  let o' : Obj D l b' Xo.s :=
    { t := Xo.univ.t
      proper := Xo.univ.proper
      ample := Xo.univ.ample
      ktriv := Xo.univ.ktriv
      eta := fun a => Xo.univ.eta (g.f l.M a)
      eta_add := fun a c => by simp only [map_add, Xo.univ.eta_add]
      eta_ker := fun a ha => Xo.univ.eta_ker _ (GlobalTheory.LevelTwist.map_mem_smul_top _ _ ha)
      etaA := fun a => Xo.univ.etaA (g.f l.A a)
      etaA_add := fun a c => by simp only [map_add, Xo.univ.etaA_add]
      etaA_ker := fun a => by simp only [map_nsmul, Xo.univ.etaA_ker]
      geom := fun k _ _ x β hx => by
        obtain ⟨hdet, I, hI1, hI2, hI3⟩ := Xo.univ.geom k x β hx
        refine ⟨hdet, GlobalTheory.LevelTwist.twist I g hν, ?_, fun a => ?_, fun a ha => ?_⟩
        · rw [GlobalTheory.LevelTwist.twist_ζ, Units.val_zpow_eq_zpow_val, hI1, ← map_zpow₀]
          exact congrArg β hζ.symm
        · rw [GlobalTheory.LevelTwist.twist_ev]
          exact hI2 _
        · rw [GlobalTheory.LevelTwist.twist_ev]
          exact hI3 _ (GlobalTheory.LevelTwist.map_mem_smul_top _ _ ha) }
  let o := GlobalTheory.objRestrictBase σ o' hρ rfl
  obtain ⟨f, ⟨hf, ⟨p⟩⟩, -⟩ := Xo.rep Xo.X (Xo.s ≫ spMap σ) (isReduced_moduli Xo) o
  refine ⟨f, p.toSABMap, hf, fun a => ?_, fun a => p.etaA a⟩
  have e := GlobalTheory.Moduli.LevelAction.eta_congr Xo.univ (hg a)
  have := p.eta a
  change (Xo.univ.eta (g.f l.M a)).left ≫ _ = _ at this
  rw [e] at this
  exact this
end GlobalTheory.LevQuot
