-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.thetaTransportLaw
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:47:47.615827+00:00
-- url     : https://prove2.me/submissions/7035e45c-1290-4d9c-8c6a-ceb78f277419

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfProper
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_HeckeFrCompare_isog_iff
import Theorems.hex_ec.hex_64.Thm_GlobalTheory_HeckePointLaw_isHkIsog_etale_unique
import Theorems.hex_16.hex_db.Thm_GlobalTheory_RigIsoDescent_exists_isRigIso_of_gen
import Theorems.hex_ed.hex_65.Thm_GlobalTheory_ThetaTrace_IsMulPull_unique
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_ThetaTrace_IsRigIso_val_unique
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_32.hex_72.Thm_GlobalTheory_ThetaTrace_exists_isRepsModTors
import Theorems.hex_dc.hex_cb.Thm_GlobalTheory_ThetaTrace_isPointed_of_isHkIsog
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_49.hex_1d.Thm_GlobalTheory_ThetaTrace_transKer_of_isHkIsog
import Theorems.hex_a6.hex_e1.Thm_GlobalTheory_ThetaTraceTest_sec_eq_of_surjective
import Theorems.hex_13.hex_1b.Thm_GlobalTheory_ThetaTransport_eq_zero_of_trace
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_ThetaTransport_exists_isoGen
import Theorems.hex_64.hex_2e.Thm_GlobalTheory_ThetaTransport_exists_trace
import Theorems.hex_f3.hex_b1.Thm_GlobalTheory_ThetaTransport_isIntegral_gx
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_ThetaTransport_isThGen_iff
import Theorems.hex_34.hex_21.Thm_GlobalTheory_ThetaTransport_sum_reps_eq
import Theorems.hex_b7.hex_54.Thm_GlobalTheory_ThetaTransport_term_transl
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaTransport
section Univ
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
section Main
variable {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {Ψ : Gx x ⟶ Gx x'}
theorem existsUnique_trace (h : IsSplitOff l P p) (hC : Xo.univ.t.HeckeKer (Over.mk x) Dw P p i C)
    (hΨ : IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori.IsHeckeIsog p C Ψ) (s : LB.Sec (PPx x)) :
    (∃! s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s') ∧
      ∀ s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s' → (∀ j, s'.f j = 0) → ∀ j, s.f j = 0 := by
  obtain ⟨ψ, rfl⟩ := (conj x x').surjective Ψ
  obtain ⟨f, hf⟩ := (isog_iff ((Nat.Prime.coprime_iff_not_dvd h.2.2.1).2 h.2.2.2.2) _ _ _ _).2 hΨ
  obtain ⟨⟨a₁, a₂, a₃⟩, -⟩ := isHkIsog_etale_unique Xo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hC hf
  have : Etale (conj x x' ψ) := by rw [conj_apply]; infer_instance
  have : QuasiCompact (conj x x' ψ) := by rw [conj_apply]; infer_instance
  have : Surjective (conj x x' ψ) := by rw [conj_apply]; infer_instance
  obtain rfl := transKer_of_isHkIsog hf
  have hst := fun a ha => hC.1 a ha H.w0
  have hA := isAbelianScheme_of_proper Xo.univ.t Xo.univ.proper
  have hG := abelianSchemeLaws_all.1.globalFns
  refine ⟨?_, fun s' hs' h0 => ?_⟩
  · obtain ⟨β₀, h₀⟩ := exists_isoGen h.2.2.1 hf
    obtain ⟨β, hβ⟩ := RigIsoDescent.exists_isRigIso_of_gen (isPointed_of_isHkIsog hf) β₀ h₀
    obtain ⟨s₁, hs⟩ := exists_isMulPull p s
    have : Finite (transKer Xo.univ.t.G (conj x x' ψ)) :=
      Nat.finite_of_card_ne_zero (hC.2.2.2.2.1.trans_ne (pow_ne_zero _ h.2.2.1.ne_zero))
    obtain ⟨n, r, hr⟩ := exists_isRepsModTors (transKer Xo.univ.t.G (conj x x' ψ)) p
    obtain ⟨s', hs'⟩ := exists_trace hΨ.2.1 hβ.2.1 hs hst hr
    refine ⟨s', isThetaTrace_iff.2 ⟨β, s₁, n, r, hβ, hs, hr, hs'⟩, fun u hu => ?_⟩
    obtain ⟨β', s₂, n', r', hβ', hs₂, hr', hu'⟩ := isThetaTrace_iff.1 hu
    obtain rfl := hs.unique hG hA hs₂
    have := isIntegral_gx x'
    refine ThetaTraceTest.sec_eq_of_surjective (L := Xo.univ.t.PP) (conj x x' ψ) fun z J hJ => ?_
    rw [← Category.id_comp (conj x x' ψ), hu' _ _ z J hJ, hs' _ _ z J hJ]
    have e := sum_reps_eq hr' hr (fun b => ((val β (𝟙 _ ≫ (translT _ b).left) z J)⁻¹).val *
      sv _ Xo.univ.t.PP s₁ (𝟙 _ ≫ (translT _ b).left) z J) (term_transl hΨ.2.1 hβ.2.1 hs hst (𝟙 _) z hJ)
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun j _ => by rw [hβ'.val_unique hG hA hβ _ z hJ]
  · obtain ⟨β, s₁, n, r, hβ, hs, hr, hv⟩ := isThetaTrace_iff.1 hs'
    refine eq_zero_of_trace h.2.2.1.pos hβ.2.1 hs hr fun q z J hJ => (hv _ q z J hJ).symm.trans ?_
    exact (congrArg (gs _ z _) (h0 _)).trans ((gs_eq _ _ _
      (hJ.mem (fun _ : Fin 1 => (snd (Over.mk x') Xo.univ.t.G).left) _) _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)))
end Main
end Univ
end GlobalTheory.ThetaTransport
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaTransport
section Univ
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
section Main
variable {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {Ψ : Gx x ⟶ Gx x'}
theorem existsUnique_trace_isThGen [Algebra c.F Ω] (h : IsSplitOff l P p) (hx : x ≫ Xo.s = sOf c Ω)
    (hC : Xo.univ.t.HeckeKer (Over.mk x) Dw P p i C) (hΨ : IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori.IsHeckeIsog p C Ψ) {s : LB.Sec (PPx x)}
    (hs : IsThGen x s) : (∃! s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s') ∧
      ∀ s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s' → IsThGen x' s' :=
  ⟨(existsUnique_trace h hC hΨ s).1, fun s' hs' => (isThGen_iff (hΨ.1.trans hx) s').2 fun h0 =>
    (isThGen_iff hx s).1 hs ((existsUnique_trace h hC hΨ s).2 s' hs' h0)⟩
end Main
end Univ
end GlobalTheory.ThetaTransport
end
end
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
theorem solution : GlobalTheory.HeckePointLaw.ThetaTransportLaw := by
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ h =>
  ⟨fun _ _ _ _ _ _ _ _ _ hx hC hΨ hs =>
      have k := existsUnique_trace_isThGen h hx hC hΨ hs
      k.1.exists.imp fun s' hs' => ⟨k.2 s' hs', hs'⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ hx hC hΨ hs _ _ h₁ h₂ => (existsUnique_trace_isThGen h hx hC hΨ hs).1.unique h₁ h₂⟩
