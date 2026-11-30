-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.points_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:14:24.285908+00:00
-- url     : https://prove2.me/submissions/4c997eb4-e8b6-4910-bb92-cc7f6143a3aa

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_Reg_NormalCharts_vV_of_irreducible
import Theorems.hex_05.hex_48.Thm_GlobalTheory_Reg_NormalCharts_exists_ramification
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_Reg_NormalCharts_evR_generic
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_Reg_NormalCharts_chV_point
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_BaseChangeComponents_incl_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_Reg_evR_baseChange_of_isReduced
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_Reg_openChart_regular_away
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_dvr_finite_over_complete_dvr
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BaseChangeComponents.incl_tmul



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} (P : PChart Xo c β)
  {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [IsDomain A]
  [Algebra O A] (io : c.F →+* FractionRing O) (α : P.Ω →+* FractionRing A)
variable (hβ : ∀ a, io (β a) ∈ Set.range (algebraMap O (FractionRing O)))
  (hK : ∀ (k : c.F) (a b : O), io k * algebraMap O _ b = algebraMap O _ a →
    α (algebraMap c.F P.Ω k) * algebraMap A _ (algebraMap O A b) = algebraMap A _ (algebraMap O A a))
  (hg : ∀ g ∈ P.gens, α g ∈ Set.range (algebraMap A (FractionRing A)))
include hβ hK hg
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution (hE : EvLaws Xo c) [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    (hfin : Finite (IsLocalRing.ResidueField O)) {la : HeightOneSpectrum (𝓞 c.F)}
    (hio : OverLa la O io 1)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra O V]
    [Module.Finite O V] (φ : A →ₐ[O] V) (hφ : ∃ e ∈ bdry P α, φ e ≠ 0) :
    ∃ (ioV : c.F →+* FractionRing V) (e : ℕ), OverLa la V ioV e ∧
      (∀ ϖ : O, Irreducible ϖ → vV (K' := FractionRing V) V
        (algebraMap V (FractionRing V) (algebraMap O V ϖ)) * ((1 : ℕ) : ℤ) = e) ∧
      ∃ v ∈ Formalism.L2.PjFree.valSet Xo c (Formalism.L2.PjFree.algCls Xo c) la, ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ),
        ∀ f ∈ sec Xo c a n, ChV φ.toRingHom e (α (evR Xo c f P.yg)) (v f) := by
  obtain ⟨hinj, hloc, hcpl, hch, hfin'⟩ := GlobalTheory.dvr_finite_over_complete_dvr O V
  obtain ⟨χ, r, hr, hχ, hv⟩ := exists_ramification (K' := FractionRing V) (F := FractionRing O)
    (algebraMap O V) hinj hloc
  have hgen : ∃ eb : A, (∃ e ∈ P.es, algebraMap A (FractionRing A) eb = α e) ∧ φ eb ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hx0⟩ := hφ
    exact hx0 ((Ideal.span_le (I := RingHom.ker φ.toRingHom)).2 (fun y hy => hcon y hy) hx)
  obtain ⟨eb, ⟨e, he, heb⟩, h0⟩ := hgen
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hφO : ∀ a : O, a ≠ 0 → φ (algebraMap O A a) ≠ 0 := fun a ha => by
    rw [φ.commutes]; exact (map_ne_zero_iff _ hinj).2 ha
  obtain ⟨ψ, hψ⟩ := (GlobalTheory.Reg.openChart_regular_away c.F P.Ω O A io P.gens e α eb ϖ hϖ (P.es_mem e he).1 heb hK
    hg).2 (FractionRing V) ((algebraMap V (FractionRing V)).comp φ.toRingHom) (by
      change algebraMap V (FractionRing V) (φ _) ≠ 0
      rw [map_mul]
      simpa using mul_ne_zero (hφO ϖ hϖ.ne_zero) h0)
  replace hψ : ∀ (r : P.R e) (x s : A), α r * algebraMap A _ s = algebraMap A _ x →
      ψ r * algebraMap V _ (φ s) = algebraMap V _ (φ x) := hψ
  let T : CDVR := { V := V }
  let ioV : c.F →+* T.Fr := χ.comp io
  letI := ioV.toAlgebra
  have hψK : ∀ k : c.F, ψ (algebraMap c.F _ k) = ioV k := by
    intro k
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) (io k)
    have hb0 : algebraMap O (FractionRing O) b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
    have h1 : io k * algebraMap O _ b = algebraMap O _ a := by
      rw [← hab, div_mul_cancel₀ _ hb0]
    have h2 := hψ (algebraMap c.F _ k) _ _ (hK k a b h1)
    rw [φ.commutes, φ.commutes, ← hχ, ← hχ, ← h1, map_mul] at h2
    exact mul_right_cancel₀ ((map_ne_zero χ).2 hb0) h2
  let ψ' : P.R e →ₐ[c.F] T.Fr := { ψ with commutes' := hψK }
  obtain ⟨z, hz⟩ := hE.bc _ _ ψ' (P.y e he)
  have hint : Integral T ioV z := by
    refine P.int e he T ioV ψ' (fun a => ?_) (fun g hg' => ?_) z hz
    · obtain ⟨x, hx⟩ := hβ a
      exact ⟨algebraMap O V x, by rw [← hχ, hx]; rfl⟩
    · obtain ⟨x, hx⟩ := hg g hg'
      have := hψ g x 1 (by rw [map_one, mul_one, hx])
      rw [map_one, map_one, mul_one] at this
      exact ⟨φ x, this.symm⟩
  let y : IntFr Xo c T ioV := ⟨z, hE.test _ z, hint⟩
  have hov : OverLa la V ioV (r * 1) := hio.bc χ hr hv
  refine ⟨ioV, r * 1, hov, fun π hπ => ?_, _, ⟨PtV.mk (T := T) la hov y (hfin' hfin) () trivial, rfl⟩,
    fun a n f hf => ?_⟩
  · rw [← hχ, hv, vV_of_irreducible hπ]; simp
  · change ChV _ _ _ (nval T.V (r * 1) (evI y f))
    rw [evR_generic P hE hf e he]
    have : evI y f = ψ (evR Xo c f (P.y e he)) :=
      evR_baseChange_of_isReduced E H Dw l Xo c hE a n f hf _ _ ψ' _ _ hz
    rw [this]
    exact (chV_point P io α hβ hK hg φ.toRingHom e he ψ hψ hφO).2 _ _
end GlobalTheory.Reg.NormalCharts
